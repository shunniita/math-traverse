(() => {
  const book = JSON.parse(document.getElementById('book-data').textContent);
  const pages = new Map(book.map(page => [page.id, page]));
  const sections = new Map(book.flatMap(page => page.headings.map(h => [h.id, page.id])));
  for (const page of book) {
    for (const anchor of page.anchors ?? []) sections.set(anchor, page.id);
  }
  const main = document.getElementById('reading');
  const sidebar = document.getElementById('sidebar');
  const menu = document.getElementById('menu-toggle');
  const search = document.getElementById('search');
  let current = 'home';
  let fontSize = 18;
  const load = key => { try { return localStorage.getItem(key); } catch { return null; } };
  const save = (key, value) => { try { localStorage.setItem(key, value); } catch { /* Reading also works without storage. */ } };
  function setMenu(open) {
    sidebar.classList.toggle('open', open);
    menu.setAttribute('aria-expanded', String(open));
  }
  function navigate() {
    const anchor = decodeURIComponent(location.hash.slice(1)) || 'home';
    const id = pages.has(anchor) || anchor === 'home' ? anchor : sections.get(anchor);
    if (!id) return;
    if (current !== id || !main.querySelector('[data-document]')) {
      main.replaceChildren(document.getElementById(`page-${id}`).content.cloneNode(true));
      current = id;
    }
    const page = pages.get(id);
    document.title = page ? `${page.title} | 数学縦走` : '数学縦走 — 読書版';
    document.getElementById('current-title').textContent = page?.title || '読書版';
    document.querySelectorAll('#sidebar a[aria-current]').forEach(a => a.removeAttribute('aria-current'));
    const link = sidebar.querySelector(`a[href="#${id}"]`);
    if (link) {
      link.setAttribute('aria-current', 'page');
      const volume = link.closest('details');
      if (volume) {
        document.querySelectorAll('.volume').forEach(other => { other.open = other === volume; });
        link.scrollIntoView({ block: 'nearest' });
      }
    }
    if (page?.chapter) save('math-traverse-chapter', id);
    const resume = main.querySelector('#resume');
    const previous = load('math-traverse-chapter');
    if (resume && pages.has(previous)) {
      resume.href = `#${previous}`;
      resume.hidden = false;
      resume.title = pages.get(previous).title;
    }
    setMenu(false);
    main.focus({ preventScroll: true });
    requestAnimationFrame(() => {
      fitMath();
      if (sections.has(anchor)) document.getElementById(anchor)?.scrollIntoView();
      else window.scrollTo(0, 0);
      updateProgress();
    });
  }
  function fitMath() {
    main.querySelectorAll('.math-scroll').forEach(el => el.classList.remove('math-scroll'));
    const wide = [...main.querySelectorAll('.katex')].filter(el => {
      if (el.closest('.katex-display')) return false;
      const block = el.closest('p,li,td,h1,h2,h3,article');
      return block && el.getBoundingClientRect().width > block.clientWidth;
    });
    wide.forEach(el => el.classList.add('math-scroll'));
  }
  function updateProgress() {
    const range = document.documentElement.scrollHeight - innerHeight;
    document.getElementById('progress').style.width = `${range > 0 ? Math.min(100, scrollY / range * 100) : 100}%`;
  }
  function setFont(size) {
    fontSize = Math.max(16, Math.min(24, size));
    document.documentElement.style.setProperty('--reading-size', `${fontSize}px`);
    save('math-traverse-font', String(fontSize));
    document.getElementById('font-down').disabled = fontSize === 16;
    document.getElementById('font-up').disabled = fontSize === 24;
    fitMath();
  }
  let searchTimer;
  search.addEventListener('input', () => {
    clearTimeout(searchTimer);
    searchTimer = setTimeout(() => {
      const query = search.value.trim().toLocaleLowerCase();
      const results = document.getElementById('search-results');
      document.getElementById('volume-list').hidden = Boolean(query);
      results.hidden = !query;
      results.replaceChildren();
      const hits = query ? book.filter(page => page.chapter && page.text.toLocaleLowerCase().includes(query)) : [];
      document.getElementById('search-status').textContent = query ? `${hits.length}章が見つかりました` : '';
      for (const page of hits) {
        const link = document.createElement('a');
        link.href = `#${page.id}`;
        link.textContent = page.title;
        const snippet = document.createElement('small');
        const at = page.text.toLocaleLowerCase().indexOf(query);
        snippet.textContent = `…${page.text.slice(Math.max(0, at - 20), at + query.length + 45).replace(/\s+/g, ' ')}…`;
        link.append(snippet);
        results.append(link);
      }
    }, 150);
  });
  menu.addEventListener('click', () => setMenu(!sidebar.classList.contains('open')));
  sidebar.addEventListener('click', event => { if (event.target.closest('a')) setMenu(false); });
  document.addEventListener('keydown', event => { if (event.key === 'Escape') setMenu(false); });
  document.getElementById('font-down').addEventListener('click', () => setFont(fontSize - 1));
  document.getElementById('font-up').addEventListener('click', () => setFont(fontSize + 1));
  document.getElementById('print').addEventListener('click', () => window.print());
  window.addEventListener('hashchange', navigate);
  window.addEventListener('scroll', updateProgress, { passive: true });
  window.addEventListener('resize', fitMath);
  document.fonts.ready.then(fitMath);
  setFont(Number(load('math-traverse-font')) || 18);
  navigate();
})();
