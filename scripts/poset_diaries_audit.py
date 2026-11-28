"""Audit exact-head compiled modules after a full or partial build.

Batch imports to avoid starting Lean once per small module. Every expected
declaration is still checked separately; a failed batch is retried module by
module. Modules containing #check directives are always audited in isolation.
The workflow removes the local build directory before compilation.
"""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BATCH_SIZE = 12
groups = {}
module = None
for line in (ROOT / "PosetDiariesChecks.lean").read_text().splitlines():
    if line.startswith("-- audit-module: "):
        module = line.split(": ", 1)[1]
        groups.setdefault(module, [])
    elif line.startswith(("#print axioms ", "#check ")):
        assert module is not None
        if line not in groups[module]:
            groups[module].append(line)


def parse_axioms(output):
    seen = {}
    for name, axioms in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S
    ):
        seen[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        seen[name] = set()
    return seen


def expected_axioms(modules):
    return {
        d.removeprefix("#print axioms ")
        for m in modules
        for d in groups[m]
        if d.startswith("#print axioms ")
    }


def invoke(audit, modules):
    imports = "\n".join("import " + m for m in modules)
    directives = list(dict.fromkeys(d for m in modules for d in groups[m]))
    audit.write_text(imports + "\n\n" + "\n".join(directives) + "\n")
    proc = subprocess.run(
        ["lake", "env", "lean", str(audit)],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )
    output = proc.stdout + proc.stderr
    return proc.returncode, output, parse_axioms(output)


def module_result(module, seen, returncode, output):
    expected = expected_axioms([module])
    actual = {name: seen[name] for name in expected if name in seen}
    bad = {name: sorted(ax - ALLOWED) for name, ax in actual.items() if ax - ALLOWED}
    missing = sorted(expected - actual.keys())
    ok = returncode == 0 and not bad and not missing and "sorryAx" not in output
    return {
        "status": "passed" if ok else "failed",
        "checked": sorted(actual),
        "missing": missing,
        "unexpected_axioms": bad,
    }


results = {}
compiled = []
isolated = []
for module, directives in groups.items():
    artifact = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    if not artifact.is_file():
        results[module] = {"status": "not-built"}
        print(f"{module}: not built on this head", flush=True)
    elif any(d.startswith("#check ") for d in directives):
        isolated.append(module)
    else:
        compiled.append(module)

with tempfile.TemporaryDirectory() as tmp:
    audit = Path(tmp) / "Audit.lean"
    batches = [compiled[i : i + BATCH_SIZE] for i in range(0, len(compiled), BATCH_SIZE)]
    batches.extend([module] for module in isolated)
    for batch in batches:
        returncode, output, seen = invoke(audit, batch)
        print(f"--- {', '.join(batch)} ---\n{output}", flush=True)
        expected = expected_axioms(batch)
        failed_batch = (
            returncode != 0
            or not expected.issubset(seen)
            or any(seen[name] - ALLOWED for name in expected if name in seen)
            or "sorryAx" in output
        )
        if failed_batch and len(batch) > 1:
            # Preserve the precise per-module diagnostic and do not promote
            # any module on the strength of a failed combined invocation.
            for module in batch:
                rc, out, individual = invoke(audit, [module])
                print(f"--- retry {module} ---\n{out}", flush=True)
                results[module] = module_result(module, individual, rc, out)
        else:
            for module in batch:
                results[module] = module_result(module, seen, returncode, output)

(ROOT / "poset-diaries-audit.json").write_text(json.dumps(results, indent=2) + "\n")
sys.exit(int(any(result["status"] == "failed" for result in results.values())))
