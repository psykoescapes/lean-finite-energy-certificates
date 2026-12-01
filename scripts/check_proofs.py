"""Check the public declarations, examples, and exact axiom allowlist."""
import re
import subprocess
import sys
from pathlib import Path

expected = {
    "PinnedStress.exists_detecting_vector",
    "PinnedStress.pointwise_energy_iff_uniform_zero_support",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("PinnedStress.lean", "Audit.lean"):
    source = Path(name).read_text(encoding="utf-8")
    blocked = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|"
                        r"run_cmd|run_tac|extern|partial)\b", source)
    if blocked:
        sys.exit(f"Forbidden source token in {name}: {blocked.group()}")

test = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "Audit.lean"],
                      capture_output=True, text=True, encoding="utf-8")
sys.stdout.write(test.stdout)
sys.stderr.write(test.stderr)
if test.returncode:
    sys.exit(test.returncode)
records = re.findall(r"(?m)^'([^']+)' depends on axioms: \[([^\]]*)\]$",
                     test.stdout)
if len(records) != len(expected) or {name for name, _ in records} != expected:
    sys.exit("Unexpected declaration list in the Lean axiom audit")
for name, dependencies in records:
    found = {axiom.strip() for axiom in dependencies.split(",")}
    if found != allowed:
        sys.exit(f"Unexpected axiom dependencies for {name}: {sorted(found)}")
print("Exact axiom dependencies and both usage examples verified.")
