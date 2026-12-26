#!/usr/bin/env python3
"""Controls for scripts/verify-comparator.sh: `lake comparator` has to refuse changed copies of
Challenge.lean, and all three kernels have to refuse a proof that doesn't fit its statement.
Needs Linux, bubblewrap and a finished `lake build`.  Prints one line for each control."""
import json
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CONFIG = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
PREFIX = pathlib.Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
LEAN_PATH = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
KERNELS = {"nanoda": [f"{PREFIX}/bin/nanoda_bin"], "con-ron": [f"{PREFIX}/bin/con-ron"]}
# what `lake comparator` asks of an export (primitiveTargets in Lake/CLI/Check.lean)
TARGETS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *CONFIG["theorem_names"], *CONFIG["permitted_axioms"],
    *"""Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
    Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam
    autoParam semiOutParam outParam""".split()]
FALSE_PROOF = "OreTree.spanning_tree_prescribed_odd"
# name of the control, text in Challenge.lean, changed text, must it be accepted?
COPIES = [
    ("Challenge.lean as it is", "", "", True),
    ("degree sum n + 1 changed to n", "Fintype.card V + 1 ≤ G.degree x", "Fintype.card V ≤ G.degree x", False),
    ("S may be empty", " (hne : S.Nonempty)", "", False),
    ("the size of S may be odd", " (hS : Even S.card)", "", False),
    ("only degree 1 on S", "T.degree v = 1 ∨ T.degree v = 3", "T.degree v = 1", False),
    ("T acyclic instead of a tree", "T.IsTree ∧", "T.IsAcyclic ∧", False),
    ("the vertices outside S left out", ") ∧ ∀ v ∉ S, T.degree v = 2 := by", ") := by", False),
    ("only a comment changed", "All notions are Mathlib's own", "All the notions are Mathlib's own", True),
]


def run(command, path=LEAN_PATH, **options):
    env = {**os.environ, "PATH": f"{PREFIX}/bin:{os.environ['PATH']}", "LEAN_PATH": path}
    return subprocess.run([str(c) for c in command], env=env, **options)


def export(module, path, output):
    with open(output, "wb") as f:
        run(["leanexport", module, "--", *TARGETS], path, cwd=ROOT, stdout=f, check=True)


def judge(folder, module, challenge, solution, kernels):
    config = {"challenge_module": module, "solution_module": CONFIG["solution_module"], "definition_names": [],
        "theorem_names": CONFIG["theorem_names"], "permitted_axioms": CONFIG["permitted_axioms"],
        "external_kernels": kernels}
    (folder / "config.json").write_text(json.dumps(config))
    (folder / "empty").mkdir(exist_ok=True)
    r = run(["lake", "comparator", "--config", folder / "config.json", "--challenge-from-export", challenge,
        "--solution-from-export", solution], cwd=folder / "empty", capture_output=True, text=True)
    lines = [line for line in (r.stdout + r.stderr).splitlines() if line.strip()]
    return r.returncode == 0, lines


def false_proof(source, target, theorem):
    """Copies an export and puts the statement of the theorem in the place of its proof."""
    names, changed = {0: ""}, 0
    with open(source, encoding="utf-8") as f, open(target, "w", encoding="utf-8") as g:
        for line in f:
            if '"str"' in line or line.startswith('{"thm"'):
                record = json.loads(line)
                if "in" in record and "str" in record:
                    parent = names.get(record["str"]["pre"], "")
                    names[record["in"]] = f"{parent}.{record['str']['str']}".lstrip(".")
                elif "thm" in record and names.get(record["thm"]["name"]) == theorem:
                    record["thm"]["value"] = record["thm"]["type"]
                    line, changed = json.dumps(record, separators=(",", ":")) + "\n", changed + 1
            g.write(line)
    if changed != 1:
        sys.exit(f"the export has {changed} proofs of {theorem}")


def main():
    good = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    wrong = 0
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        solution = folder / "solution.export"
        export(CONFIG["solution_module"], LEAN_PATH, solution)
        for k, (title, old, new, accept) in enumerate(COPIES):
            if old and good.count(old) != 1:
                sys.exit(f"{title}: the text is not in Challenge.lean exactly once")
            module = folder / "copies" / f"Copy{k}"
            module.mkdir(parents=True)
            (module / "Challenge.lean").write_text(good.replace(old, new) if old else good, encoding="utf-8")
            run(["lean", "-o", module / "Challenge.olean", module / "Challenge.lean"], cwd=folder,
                stdout=subprocess.DEVNULL, check=True)
            challenge = folder / f"challenge-{k}.export"
            export(f"Copy{k}.Challenge", f"{folder / 'copies'}:{LEAN_PATH}", challenge)
            accepted, lines = judge(folder, f"Copy{k}.Challenge", challenge, solution, {})
            wrong += accepted != accept
            print(f"{title:<56}{'accepted' if accepted else 'refused'}: {lines[-1]}", flush=True)
            if k:
                challenge.unlink()
        broken = folder / "false.export"
        false_proof(solution, broken, FALSE_PROOF)
        for kernel, kernels in [("Lean", {}), *((k, {k: v}) for k, v in KERNELS.items())]:
            accepted, lines = judge(folder, "Copy0.Challenge", folder / "challenge-0.export", broken, kernels)
            said = next((l for l in lines if "kernel" in l and "Running" not in l), lines[-1])
            wrong += accepted
            print(f"{'false proof of the theorem, ' + kernel:<56}{'accepted' if accepted else 'refused'}: {said[:200]}", flush=True)
    sys.exit(f"{wrong} controls went wrong" if wrong else 0)


main()
