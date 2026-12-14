import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import MarkdownIt from 'markdown-it';
import katex from 'katex';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const read = name => fs.readFileSync(path.join(root, name), 'utf8');
const md = new MarkdownIt({ html: false });
const escape = md.utils.escapeHtml;
const documents = [];
const volumes = [];
const mathErrors = [];
let mathCount = 0;

function addDocument(source, id, volume = '', chapter = false) {
  const text = read(source).replace(/<!--[^]*?-->/g, '').trim();
  const title = text.match(/^#\s+(.+)/m)?.[1] ?? path.basename(source, '.md');
  const doc = { source, id, volume, chapter, title, text, headings: [] };
  documents.push(doc);
  return doc;
}

addDocument('原稿/README.md', 'introduction');
for (const volume of [...Array.from({ length: 10 }, (_, i) => `${i}巻`), 'EX']) {
  const id = volume === 'EX' ? 'ex' : `v${parseInt(volume, 10)}`;
  const intro = addDocument(`原稿/${volume}/README.md`, id, volume);
  const chapters = fs.readdirSync(path.join(root, '原稿', volume))
    .filter(name => /^\d+_.*\.md$/.test(name)).sort()
    .map(name => addDocument(`原稿/${volume}/${name}`, `${id}-c${parseInt(name, 10)}`, volume, true));
  volumes.push({ id, title: intro.title, chapters });
}
for (const name of ['PROOF_AUDIT.md', 'PROOF_SKELETON.md', 'REVISION_AUDIT.md']) {
  addDocument(`原稿/${name}`, name.replace('.md', '').toLowerCase());
}
for (const [i, name] of ['数学書_全巻目次案.md', 'コラム・小ネタ案.md', '引き継ぎ資料.md', 'README.md'].entries()) {
  addDocument(name, `reference-${i}`);
}
const ledger = addDocument('lean/README.md', 'lean-verification');
const bySource = new Map(documents.map(doc => [doc.source, doc]));
const chapters = documents.filter(doc => doc.chapter);
const chapterIds = new Set(chapters.map(doc => doc.id));
if (chapterIds.size !== chapters.length) throw new Error('Duplicate chapter number');

// Keep the Markdown illustrations usable on their own and in the single-file reader.
const renderImage = md.renderer.rules.image;
let figureCount = 0;
md.renderer.rules.image = (tokens, i, options, doc, renderer) => {
  const token = tokens[i];
  const src = token.attrGet('src');
  const file = path.posix.join(path.posix.dirname(doc.source), src);
  if (!/^原稿\/figures\/[a-z0-9-]+\.svg$/.test(file) || !token.content.trim()) {
    throw new Error('Expected a local SVG with alternative text in ' + doc.source + ': ' + src);
  }
  const svg = read(file);
  const size = svg.match(/<svg\b[^>]*\bviewBox="0 0 (\d+) (\d+)"/);
  if (!size) throw new Error('Expected a zero-origin SVG viewBox in ' + file);
  token.attrSet('width', size[1]);
  token.attrSet('height', size[2]);
  const data = Buffer.from(svg).toString('base64');
  token.attrSet('src', 'data:image/svg+xml;base64,' + data);
  figureCount++;
  return renderImage(tokens, i, options, doc, renderer);
};

// Link explicit chapter citations in prose, leaving code, math and Markdown links intact.
const renderText = md.renderer.rules.text;
md.renderer.rules.text = (tokens, i, options, doc, renderer) => {
  // Math is already protected and code has its own renderer. A braced script
  // in a prose token would otherwise be printed literally, even in a heading.
  const rawScript = tokens[i].content.match(/[\^_]\{[^}\n]*\}/);
  if (rawScript) throw new Error('Unrendered TeX in ' + doc.source + ': ' + rawScript[0]);
  const text = renderText(tokens, i, options, doc, renderer);
  if (!doc.chapter || !text.includes('巻') || tokens.some(t => t.type === 'link_open')) return text;
  return text.replace(/(?<![\d〜～])([0-9]|EX|本)巻(\d+)章/g, (label, volume, n) => {
    const v = volume === '本' ? doc.volume.replace('巻', '') : volume;
    const id = `${v === 'EX' ? 'ex' : 'v' + v}-c${Number(n)}`;
    if (!chapterIds.has(id)) throw new Error(`Unknown chapter in ${doc.source}: ${label}`);
    return id === doc.id ? label : `<a href="#${id}">${label}</a>`;
  });
};

// Protect TeX before Markdown parses tables, emphasis, or backslash escapes.
// Code spans and fenced blocks are deliberately passed through unchanged.
const protectedSpans = /(^```[^]*?^```[^\n]*$|^~~~[^]*?^~~~[^\n]*$|(`+)[^]*?\2)|(?<!\\)(\$\$[^]*?(?<!\\)\$\$|\$[^\n$]+?(?<!\\)\$)/gm;
function prepareMath(text, doc) {
  if (text.includes('MATHREADERTOKEN')) throw new Error(`Reserved marker in ${doc.source}`);
  const spans = [];
  const prepared = text.replace(protectedSpans, (match, code) => {
    if (code) return match;
    const display = match.startsWith('$$');
    const tex = match.slice(display ? 2 : 1, display ? -2 : -1);
    let rendered;
    mathCount++;
    try {
      rendered = katex.renderToString(tex, {
        displayMode: display, throwOnError: true, strict: 'ignore', trust: false,
        macros: { '∎': '\\blacksquare' },
        output: 'htmlAndMathml',
      });
    } catch (error) {
      mathErrors.push({ source: doc.source, tex, message: error.message });
      rendered = `<span class="math-fallback" title="原稿の数式をそのまま表示">${escape(match)}</span>`;
    }
    const marker = `MATHREADERTOKEN${spans.length}END`;
    spans.push({ marker, rendered, original: match });
    return marker;
  });
  return { prepared, spans };
}
const restore = (text, spans, field) => text.replace(/MATHREADERTOKEN(\d+)END/g, (_, i) => spans[Number(i)][field]);

for (const doc of documents) {
  const { prepared, spans } = prepareMath(doc.text, doc);
  doc.spans = spans;
  doc.tokens = md.parse(prepared, {});
  let section = 0;
  for (let i = 0; i < doc.tokens.length; i++) {
    const token = doc.tokens[i];
    if (token.type !== 'heading_open') continue;
    const title = restore(doc.tokens[i + 1].content, spans, 'original');
    const id = `${doc.id}-s${section++}`;
    token.attrSet('id', id);
    doc.headings.push({ id, title, level: Number(token.tag.slice(1)), inline: doc.tokens[i + 1].content });
  }
}

const brokenLinks = [];
const downloads = new Map([
  ['.json', { prefix: '原稿/', mediaType: 'application/json' }],
  ['.lean', { prefix: 'lean/', mediaType: 'text/plain;charset=utf-8' }],
]);
function rewriteLinks(tokens, doc) {
  for (const token of tokens) {
    if (token.type === 'link_open') {
      const href = token.attrGet('href');
      if (href && !/^(?:[a-z][\w+.-]*:|\/\/)/i.test(href)) {
        const [rawPath, rawFragment] = decodeURIComponent(href).split('#');
        const source = rawPath ? path.posix.normalize(path.posix.join(path.posix.dirname(doc.source), rawPath)) : doc.source;
        const target = bySource.get(source);
        const download = downloads.get(path.posix.extname(source));
        if (target) {
          let id = target.id;
          if (rawFragment) {
            const heading = target.headings.find(h => h.title.toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, '').replace(/\s/g, '-') === rawFragment);
            if (!heading) brokenLinks.push({ source: doc.source, href });
            else id = heading.id;
          }
          token.attrSet('href', `#${id}`);
        } else if (source === 'build/数学縦走.html') {
          token.attrSet('href', '#home');
        } else if (download && source.startsWith(download.prefix) && fs.existsSync(path.join(root, source))) {
          token.attrSet('href', `data:${download.mediaType};base64,${Buffer.from(read(source)).toString('base64')}`);
          token.attrSet('download', path.posix.basename(source));
        } else {
          brokenLinks.push({ source: doc.source, href });
        }
      }
    }
    if (token.children) rewriteLinks(token.children, doc);
  }
}

// Use the same Markdown table for the chapter notes and the full verification ledger.
function* tableRows(tokens) {
  let row;
  for (const token of tokens) {
    if (token.type === 'tr_open') row = { token, cells: [] };
    if (token.type === 'th_open') row = null;
    if (row && token.type === 'inline') row.cells.push(token.children);
    if (token.type === 'tr_close' && row) {
      yield row;
      row = null;
    }
  }
}

function indexProofs(doc) {
  const proofs = new Map();
  for (const { token, cells } of tableRows(doc.tokens)) {
    const [source, files, scope] = cells;
    const id = source[0]?.attrGet('href')?.slice(1);
    if (!chapterIds.has(id) || proofs.has(id)) throw new Error(`Invalid or duplicate Lean row: ${id}`);
    if (cells.length !== 3 || !files.some(t => t.attrGet('download')?.endsWith('.lean')) || !scope.length)
      throw new Error(`Missing Lean file or verification scope: ${id}`);
    const anchor = `proof-${id}`;
    token.attrSet('id', anchor);
    const description = restore(md.renderer.renderInline(scope, md.options, doc), doc.spans, 'rendered');
    proofs.set(id, `<details class="proof-note"><summary>この章で Lean が検証した範囲</summary>
      <p>${description}</p><a href="#${anchor}">検証台帳と証明ファイル</a></details>`);
  }
  for (const chapter of chapters) {
    if (!proofs.has(chapter.id)) throw new Error(`No Lean verification entry: ${chapter.source}`);
  }
  doc.anchors = [...proofs.keys()].map(id => `proof-${id}`);
  return proofs;
}

for (const doc of documents) rewriteLinks(doc.tokens, doc);
const proofs = indexProofs(ledger);
for (const doc of documents) {
  const content = restore(md.renderer.render(doc.tokens, md.options, doc), doc.spans, 'rendered');
  const position = chapters.indexOf(doc);
  const navLink = (other, label) => other ? `<a href="#${other.id}"><small>${label}</small>${escape(other.title)}</a>` : '<span></span>';
  const nextPrevious = doc.chapter ? `<nav class="chapter-navigation" aria-label="前後の章">${navLink(chapters[position - 1], '← 前の章')}${navLink(chapters[position + 1], '次の章 →')}</nav>` : '';
  const toc = doc.headings.filter(h => h.level === 2);
  const guide = doc.volume && !doc.chapter ? ' class="volume-guide"' : '';
  doc.html = `<article${guide} data-document="${doc.id}"><div class="eyebrow">${escape(doc.volume || '資料')} ${doc.chapter ? `　全${chapters.length}章中 ${position + 1}章目` : ''}</div>
    ${toc.length ? `<details class="section-toc"><summary>目次 · ${toc.length}節</summary><ol>${toc.map(h => `<li><a href="#${h.id}">${restore(escape(h.inline), doc.spans, 'rendered')}</a></li>`).join('')}</ol></details>` : ''}
    ${content}${proofs.get(doc.id) ?? ''}${nextPrevious}<footer class="source-note">原稿：${escape(doc.source)}</footer></article>`;
}

const katexDist = path.join(root, 'node_modules/katex/dist');
const fontCss = fs.readFileSync(path.join(katexDist, 'katex.min.css'), 'utf8')
  .replace(/url\(([^)]+)\)/g, (_, url) => {
    const name = url.replace(/['"]/g, '');
    const extension = path.extname(name).slice(1);
    return `url(data:font/${extension};base64,${fs.readFileSync(path.join(katexDist, name)).toString('base64')})`;
  });
const mathLogo = katex.renderToString('e^{i\\pi}+1=0', { output: 'htmlAndMathml' });
const home = `<article class="cover"><div class="eyebrow">MATHEMATICAL TRAVERSE / 読書版</div>
  <h1>数学縦走</h1><p class="cover-subtitle">1+1=2 から、オイラーの等式へ。</p>
  <div class="cover-equation">${mathLogo}</div>
  <p class="cover-description">算数から解析、幾何、代数へ。<br>一つずつ積み上げて、数学の山々を歩く。</p>
  <div class="cover-actions"><a class="primary" href="#v1-c1">1巻から読み始める →</a><a href="#v0-c1">基礎の0巻から</a><a href="#introduction">はじめに・目的別の読み方</a><a id="resume" hidden>続きから読む</a></div>
  <div class="cover-meta">0–9巻 ＋ EX <span>／</span> 全${chapters.length}章 <span>／</span> オフライン対応</div>
  <h2>全巻目次</h2><div class="volume-grid">${volumes.map(v => `<a href="#${v.id}"><span>${escape(v.title.split(/[：:]/)[0])}</span><strong>${escape(v.title.replace(/^[^：:]+[：:]\s*/, ''))}</strong><small>${v.chapters.length}章　→</small></a>`).join('')}</div>
  <p class="cover-foot"><a href="#lean-verification">Lean 検証台帳</a> · <a href="#reference-0">節までの全巻目次</a></p></article>`;
const sidebar = volumes.map(v => `<details class="volume" data-volume="${v.id}"><summary>${escape(v.title)}</summary><a class="volume-intro" href="#${v.id}">この巻の案内</a>${v.chapters.map(doc => `<a data-chapter="${doc.id}" href="#${doc.id}">${escape(doc.title.replace(/^(?:\d+巻|EX巻|EX)\s*\d+章\s*/, ''))}</a>`).join('')}</details>`).join('');
const metadata = documents.map(({ id, title, chapter, headings, anchors, text }) => ({
  id, title, chapter, headings: headings.map(({ id, title, level }) => ({ id, title, level })), anchors, text,
}));
const licenses = ['node_modules/katex/LICENSE', 'node_modules/katex/dist/fonts/LICENSE'].filter(name => fs.existsSync(path.join(root, name))).map(read).join('\n\n');
const html = `<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>数学縦走 — 読書版</title>
<style>${fontCss}\n${read('tools/reader.css')}</style></head>
<body><a class="skip-link" href="#reading">本文へ移動</a>
<header class="topbar"><button id="menu-toggle" aria-controls="sidebar" aria-expanded="false">☰ <span>目次</span></button><a class="brand" href="#home">数学縦走</a><span id="current-title">読書版</span><div class="reading-tools"><button id="font-down" aria-label="文字を小さく">A−</button><button id="font-up" aria-label="文字を大きく">A＋</button><button id="print">この章を印刷</button></div></header>
<aside id="sidebar" aria-label="全巻目次"><a class="sidebar-home" href="#home">全巻の見取り図 ↗</a><label for="search">本文・章名を検索</label><input id="search" type="search" placeholder="例：帰納法、オイラー" autocomplete="off"><p id="search-status" role="status" aria-live="polite"></p><nav id="volume-list">${sidebar}</nav><nav id="search-results" aria-label="検索結果" hidden></nav></aside>
<main id="reading" tabindex="-1">${home}</main><div id="progress" aria-hidden="true"></div>
<noscript><p class="no-script">章の切り替えにはJavaScriptを有効にしてください。</p></noscript>
<template id="page-home">${home}</template>${documents.map(doc => `<template id="page-${doc.id}">${doc.html}</template>`).join('\n')}
<script id="book-data" type="application/json">${JSON.stringify(metadata).replace(/</g, '\\u003c')}</script>
<script>${read('tools/reader.js')}</script>
<!-- KaTeX and bundled fonts licenses:\n${licenses.replace(/--/g, '—')} -->
</body></html>`;
fs.mkdirSync(path.join(root, 'build'), { recursive: true });
fs.writeFileSync(path.join(root, 'build/数学縦走.html'), html);
const report = { chapters: chapters.length, leanEntries: proofs.size, volumes: volumes.length, documents: documents.length, figures: figureCount, mathCount, mathErrors, brokenLinks, bytes: Buffer.byteLength(html) };
fs.writeFileSync(path.join(root, 'build/reader-report.json'), JSON.stringify(report, null, 2));
console.log(JSON.stringify(report, null, 2));
if (mathErrors.length || brokenLinks.length) process.exitCode = 1;
