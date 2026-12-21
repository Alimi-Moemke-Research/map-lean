#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Adapted for the six MAP theorems from the Apache-2.0 verification script at
# https://github.com/Alimi-Moemke-Research/wtap-lean/blob/6df0fc79ac653f3561065491e1ebe4af4421e2c4/verify.sh
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake build Solution Challenge
python3 - > "$work/targets" <<'PY'
import json
from pathlib import Path

cfg = json.loads(Path("comparator.json").read_text())
assert (cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution")
assert len(set(cfg["theorem_names"])) == len(cfg["theorem_names"]) == 6
assert sorted(cfg["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
# Lake.CLI.Check.primitiveTargets in the pinned Lean release. Keep the
# same export order as Palomar's comparator_export_targets.
assert Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0"
primitives = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()
print("Quot", "Quot.mk", "Quot.lift", "Quot.ind", *cfg["theorem_names"],
      *cfg["permitted_axioms"], *primitives, sep="\n")
PY
mapfile -t names < "$work/targets"
test "${#names[@]}" -eq 39
lake env leanexport Solution -- "${names[@]}" > "$work/solution.ndjson"
lake env leanexport Challenge -- "${names[@]}" > "$work/challenge.ndjson"
(cd "$work" && sha256sum challenge.ndjson solution.ndjson)
if [[ ${MAP_COMPARATOR:-0} == 1 ]]; then
  lake comparator --config comparator.json --challenge-from-export "$work/challenge.ndjson" \
    --solution-from-export "$work/solution.ndjson"
fi
lake env con-ron --jobs=2 --verified --compare "$work/challenge.ndjson" "$work/solution.ndjson"
lake env lean4lean --import "$work/solution.ndjson"
if [[ ${MAP_NANODA:-0} == 1 ]]; then
  python3 - "$work" <<'PY'
import json
from pathlib import Path
import sys
work = Path(sys.argv[1])
allowed = json.loads(Path("comparator.json").read_text())["permitted_axioms"]
assert sorted(allowed) == ["Classical.choice", "Quot.sound", "propext"]
config = dict(export_file_path=str(work / "solution.ndjson"), num_threads=2,
              stack_size_bytes=134217728, permitted_axioms=allowed,
              unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
              print_success_message=True, pp_declars=[], pp_to_stdout=True)
(work / "nanoda.json").write_text(json.dumps(config))
PY
  lake env nanoda_bin "$work/nanoda.json"
fi
