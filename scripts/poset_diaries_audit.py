"""Check each exact-head compiled local module, even after a partial build."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
groups = {}
module = None
for line in (ROOT / "PosetDiariesChecks.lean").read_text().splitlines():
    if line.startswith("-- audit-module: "):
        module = line.split(": ", 1)[1]
        # A later batch can add declarations to an existing module's audit.
        groups.setdefault(module, [])
    elif line.startswith(("#print axioms ", "#check ")):
        assert module is not None
        if line not in groups[module]:
            groups[module].append(line)

results = {}
failed = False
with tempfile.TemporaryDirectory() as tmp:
    for module, directives in groups.items():
        artifact = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
        if not artifact.is_file():
            results[module] = {"status": "not-built"}
            print(f"{module}: not built on this head", flush=True)
            continue
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import " + module + "\n\n" + "\n".join(directives) + "\n")
        proc = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT,
                              text=True, capture_output=True)
        output = proc.stdout + proc.stderr
        print(f"--- {module} ---\n{output}", flush=True)
        expected = [d.removeprefix("#print axioms ") for d in directives
                    if d.startswith("#print axioms ")]
        seen = {}
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S):
            seen[name] = {a.strip() for a in axioms.split(",") if a.strip()}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
            seen[name] = set()
        bad = {name: sorted(ax - ALLOWED) for name, ax in seen.items() if ax - ALLOWED}
        missing = sorted(set(expected) - set(seen))
        ok = proc.returncode == 0 and not bad and not missing and "sorryAx" not in output
        results[module] = {"status": "passed" if ok else "failed",
                           "checked": sorted(seen), "missing": missing,
                           "unexpected_axioms": bad}
        failed |= not ok

(ROOT / "poset-diaries-audit.json").write_text(json.dumps(results, indent=2) + "\n")
sys.exit(int(failed))
