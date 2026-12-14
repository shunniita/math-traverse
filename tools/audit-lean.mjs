import { spawnSync } from "node:child_process";
import { mkdtempSync, readdirSync, rmSync, rmdirSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../", import.meta.url));
const imports = readdirSync(join(root, "lean"))
  .filter((file) => file.endsWith(".lean"))
  .map((file) => `import ${file.slice(0, -5)}`)
  .sort();
const scratchDir = mkdtempSync(join(tmpdir(), "math-traverse-audit-"));
const audit = join(scratchDir, "Audit.lean");

try {
  writeFileSync(audit, [...imports, "", "set_option maxHeartbeats 0 in", "run_cmd ProofAudit.check", ""].join("\n"));
  const result = spawnSync("lake", ["env", "lean", "-DwarningAsError=true", audit], { cwd: root, stdio: "inherit" });
  if (result.error) throw result.error;
  process.exitCode = result.status ?? 1;
} finally {
  rmSync(audit, { force: true });
  rmdirSync(scratchDir);
}
