"""Check every named theorem in the checked-in Lean sources using Lean's axiom report."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import re

allowed = {"propext", "Classical.choice", "Quot.sound"}
names = []
for path in [Path("Core136.lean"), *sorted(Path("Proof136").glob("*.lean")), Path("Proof136.lean")]:
    src = path.read_text()
    ns, = re.findall(r"^namespace ([\w.]+)$", src, re.M)
    if re.search(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|partial)\b", src):
        raise SystemExit(f"Review disallowed declaration or proof shortcut in {path}")
    for name in re.findall(r"^(?:@\[[^\n]+\] )?(?:theorem|lemma) ([\w.']+)", src, re.M):
        names.append(f"{ns}.{name}")
targets = {"Sparse.Ordered.general",
           "Sparse.Ordered.orderedSearch",
           "Sparse.Ordered.teacherLower",
           "Sparse.Ordered.properize", "Sparse.Ordered.noTeacherGap",
           "Sparse.Ordered.circuitLower",
           "Sparse.Network.fullPrefix",
           "Sparse.Network.compile",
           "Sparse.Horizon.slimSound",
           "Sparse.Horizon.slimYes",
           "Sparse.Horizon.checkSpec",
           "Sparse.Toe.collision",
           "Sparse.Short.learning",
           "Sparse.Short.streaming",
           "Sparse.Short.matrix",
           "Sparse.Short.bitSpec",
           "Sparse.Short.nearQuadratic",
           "Sparse.Short.quadraticLength",
           "Sparse.Short.streamLower",
           "Sparse.Short.malformed",
           "Sparse.Short.shortScan",
           "Sparse.Short.trafficEq",
           "Sparse.optimalLF",
           "Sparse.compactMCSP",
           "Sparse.binaryMCSP", "Sparse.localResources", "Sparse.fixedOracleMCSP",
           "Sparse.equivalenceLearning", "Sparse.Tableau.satSpec", "Sparse.Tableau.qbfSpec",
           "Sparse.Tableau.serializeBound", "Sparse.Tableau.packetToQBF", "Sparse.uniformOracleMCSP",
           "Sparse.shortOracleMCSP", "Sparse.stackLocal", "Sparse.streamExact", "Sparse.lengthError",
           "Sparse.Stack.quantifiedMachine", "Sparse.Stack.uniformToStack",
           "Sparse.Stack.programSpec", "Sparse.Stack.execCode", "Sparse.Stack.lengthPoly",
           "Sparse.Stack.stackBound", "Sparse.twoClockBound", "Sparse.Rates.planTime",
           "Sparse.jointMCSP135", "Sparse.Format135.compileBack", "Sparse.Format135.encodedValue",
           "Sparse.quadraticMCSP", "Sparse.Horizon.twoBlocks", "Sparse.Horizon.initialBound",
           "Sparse.jointPrefix",
           "Sparse.Horizon.circuitSeparated",
           "Sparse.Horizon.wireSpec",
           "Sparse.Horizon.malformed",
           "Sparse.Horizon.localBound",
           "Sparse.Horizon.channel",
           "Sparse.Horizon.mustFind",
           "Sparse.Horizon.queryBound",
           "Sparse.Horizon.rawStream",
           "Sparse.Horizon.prefixStream",
           "Sparse.Horizon.gridHit",
           "Sparse.Horizon.persistentBits"}
if not targets <= set(names) or len(set(names)) != len(names):
    raise SystemExit("Main theorem missing or duplicate declarations")
expected_modules = {"Core136", "Proof136"} | {"Proof136." + p.stem for p in Path("Proof136").glob("*.lean")}
replayed = set(re.findall(r"`((?:Core136|Proof136)(?:[.]\w+)?)", Path("Replay136.lean").read_text()))
if expected_modules != replayed:
    raise SystemExit(f"Review replay module list: {expected_modules ^ replayed}")
with TemporaryDirectory() as tmp:
    audit = Path(tmp, "Audit.lean")
    audit.write_text("import Proof136\n" + "".join(f"#print axioms {name}\n" for name in names))
    report = run(["lake", "env", "lean", str(audit)], text=True, stdout=-1, check=True).stdout
lines = report.splitlines()
if len(lines) != len(names):
    raise SystemExit(report)
for name, line in zip(names, lines):
    m = re.fullmatch(r"'(.*?)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    if not m or m[1] != name or (m[2] and not set(m[2].split(", ")) <= allowed):
        raise SystemExit("Unexpected dependency or output: " + line)
print(report, end="")
print(f"Checked {len(names)} theorem axiom reports")
