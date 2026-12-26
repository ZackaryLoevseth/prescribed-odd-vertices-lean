#!/bin/bash
# Second check: export the final theorems with everything they rest on, check them with nanoda (and con-ron),
# and run two controls that must be refused: (1) the axiom of choice not allowed, (2) two statements swapped.
# Run in the project folder after `lake build`; needs Lean 4.37.0-rc1's own tools on PATH.
OUT=${1:-/tmp/ore-check}; mkdir -p "$OUT"
N="OreTree.exists_spanning_tree OreTree.goal"
[ -s "$OUT/final.export" ] || lake env leanexport OreTree -- $N > "$OUT/final.export" || exit 2
python3 -I - "$OUT" $N <<'P'
import json, sys
out, names = sys.argv[1], sys.argv[2:]
base = {"export_file_path": out + "/final.export", "use_stdin": False, "num_threads": 4, "stack_size_bytes": 1073741824,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True, "pp_declars": names, "pp_output_path": out + "/statements.txt",
        "pp_to_stdout": False, "print_success_message": True}
def dump(c, n): json.dump(c, open(out + "/" + n + ".json", "w"), indent=1); open(c["pp_output_path"], "w").close()
dump(base, "check")
dump(dict(base, permitted_axioms=["propext", "Quot.sound"], pp_output_path=out + "/c1.txt"), "control1")
dump(dict(base, export_file_path=out + "/swapped.export", pp_output_path=out + "/c2.txt"), "control2")
lines = open(out + "/final.export").read().split("\n")
idx = {}
for l in lines:
    if '"str":{' in l and ('"exists_spanning_tree"' in l or '"goal"' in l):
        d = json.loads(l); idx[d["str"]["str"]] = d["in"]
pos = {}
for i, l in enumerate(lines):
    if l.startswith('{"thm"'):
        d = json.loads(l)
        for k, v in idx.items():
            if d["thm"]["name"] == v: pos[k] = (i, d)
(i, a), (j, b) = pos["exists_spanning_tree"], pos["goal"]
a["thm"]["type"], b["thm"]["type"] = b["thm"]["type"], a["thm"]["type"]
last = max(i, j); first = min(i, j)
lines[i], lines[j] = json.dumps(a, separators=(",", ":")), json.dumps(b, separators=(",", ":"))
lines[last:last] = [lines[first]]; del lines[first]   # both types must be defined first
open(out + "/swapped.export", "w").write("\n".join(lines))
P
for c in check control1 control2; do nanoda_bin "$OUT/$c.json" > "$OUT/$c.log" 2>&1; echo "$c: exit $? : $(grep -v '^$' "$OUT/$c.log" | tail -2 | cut -c1-160 | tr '\n' ' ')"; done
