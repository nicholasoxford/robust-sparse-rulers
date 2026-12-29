"""Fail if the axiom reports or module set differ from the declared proof surface."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check(log, subdir, modules):
    text = Path(log).read_text()
    driver = (root / subdir / "Replay.lean").read_text()
    wanted = set(re.findall(r"`((?:Ruler|Factor)\.[\w.]+)", driver))
    expected = 4 if subdir else 19
    actual = {}
    for name, axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M):
        used = set(axioms.split(", ")) if axioms else set()
        if not used <= allowed or name in actual:
            raise ValueError((name, used))
        actual[name] = used
    if len(wanted) != expected or not wanted <= actual.keys():
        raise ValueError(("Missing axiom reports", wanted - actual.keys()))
    replayed = re.findall(r"^Replayed (\w+) \(", text, re.M)
    if sorted(replayed) != sorted(modules):
        raise ValueError(("Modules", replayed, modules))
    print(f"{len(replayed)} modules replayed, {expected} named results, "
          f"{len(actual)} axiom reports within the standard set.")


if __name__ == "__main__":
    full, factors = sys.argv[1:]
    sources = [p for p in root.rglob("*.lean") if p.name != "Replay.lean" and ".lake" not in p.parts]
    check(full, "", [p.stem for p in sources])
    check(factors, "FactorProof", [p.stem for p in sources if p.parent.name == "FactorProof"])
