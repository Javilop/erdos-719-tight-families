#!/usr/bin/env python3
"""Replay hereditary deletion from source in the pinned Lean and Mathlib environment."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import shutil
import subprocess as sp

ROOT = Path(__file__).resolve().parent
MODULES = ['Hereditary' + part for part in (
    'Base Blocks Links Deletion Unit Pivot Ten Ledger Points Profile Pairs End Equality Mean Check Packing12 Packing13 Packing14 Designs Audit'
).split()]
REPORTS = (
    "Blocks.good Blocks.sharp deletion_cost deletion "
    "Critical.no_cheap_row Critical.alternative Critical.links MinimalFailure.basic "
    "pair_test eleven twelve_points Ledger.fourteen "
    "Ledger.fifteen Tight.extension no_fifteen support_reduction "
    "local_contradiction hereditary_twenty_three extra_unit through_succ "
    "through_twenty_four equality_iff Design.averaging Design.data_of_check "
    "Design.data12 Design.data13 Design.data14 design_bounds "
    "hereditary_and_extra "
).split()
FLAGS = ["lean", "-j1", "-s65520", "-E", "hasSorry", "-DwarningAsError=true",
         "-Dformat.width=1000000"]
MUTANTS = [
    ("C.card ≤ 3 ∧ ∀ X", "C.card ≤ 4 ∧ ∀ X"),
    ("W.card = 5", "W.card = 6"),
    ("C.card ≤ 3 * nu 3 F", "C.card ≤ 2 * nu 3 F"),
    ("C.card ≤ 2*Q.card+1", "C.card ≤ 2*Q.card+2"),
    ("F.card * 51", "F.card * 52"),
    ("F.card * 65", "F.card * 66"),
    ("F.card * 91", "F.card * 92"),
]

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def reports(text):
    expected = []
    for name in REPORTS:
        axioms = "propext, Classical.choice, Quot.sound"
        if name in {"Design.data12", "Design.data13", "Design.data14"}:
            axioms = "propext, Quot.sound"
        expected.append(f"'TightFamilies.{name}' depends on axioms: [{axioms}]")
    return text.strip().splitlines() == expected

def main():
    os.environ["LEAN_NUM_THREADS"] = "1"
    version = sp.check_output(["lean", "--version"], text=True).strip()
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, version)
    print(version)
    require(set(p.stem for p in ROOT.glob("Hereditary*.lean")) == set(MODULES), "Modules")
    with TemporaryDirectory(prefix="replay719-") as tmp:
        wd = Path(tmp)
        libs = [str(Path(entry).resolve()) for entry in os.environ["LEAN_PATH"].split(os.pathsep) if entry]
        os.environ["LEAN_PATH"] = os.pathsep.join([str(wd), *libs])
        deps = {}
        for mod in MODULES:
            file = ROOT / (mod + ".lean")
            source = file.read_text()
            code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", source, flags=re.S))
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b", code), mod)
            deps[mod] = {d for d in re.findall(r"^import ([\w.]+)$", source, re.M)
                         if not d.startswith("Mathlib.")}
            require(deps[mod].issubset(MODULES[:MODULES.index(mod)]), mod)
            shutil.copyfile(file, wd / file.name)
            p = sp.run([*FLAGS, "-o", mod+".olean", file.name], cwd=wd,
                       stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
            if p.stdout:
                print(p.stdout)
            require(p.returncode == 0, mod)
            print("PASS", mod, hashlib.sha256(file.read_bytes()).hexdigest())
        used = {MODULES[-1]}
        for mod in reversed(MODULES):
            if mod in used:
                used.update(deps[mod])
        require(used == set(MODULES), "Unconnected module")
        require(reports(p.stdout) and not reports("") and
                not reports(p.stdout.replace("propext", "sorryAx", 1)), "Axiom reports")
        print("PASS", len(REPORTS), "axiom reports plus two output controls")
        for a,b in MUTANTS:
            require(source.count(a) == 1, "Mutation target " + a)
            candidate = source.split("#print axioms", 1)[0].replace(a,b) + "end TightFamilies\n"
            (wd / "Altered.lean").write_text(candidate)
            test = sp.run([*FLAGS, "Altered.lean"], cwd=wd,
                          stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
            if test.returncode != 1 or test.stdout.count("error:") != 1 or "type mismatch" not in test.stdout.lower():
                print(test.stdout)
                raise RuntimeError("Unexpected result for " + a)
            print("PASS rejected target", a, "->", b)
        sp.run(["leanchecker", "--fresh", "-v", MODULES[-1]], cwd=wd, check=True)
        print("PASS fresh kernel replay", MODULES[-1], "and its imports")

if __name__ == "__main__":
    main()
