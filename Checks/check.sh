#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# After lake build, run lake env sh Checks/check.sh from the repository root.
set -eu
cd "$(dirname "$0")/.."
log=$(mktemp)
trap 'rm -f "$log"' EXIT
for source in Checks/Audit.lean Checks/AuditBackend.lean
do
  printf 'Checking %s\n' "$source"
  if ! lean -DautoImplicit=false -DwarningAsError=true "$source" >"$log"
  then
    cat "$log"
    exit 1
  fi
  expected=$(grep -c '^#print axioms ' "$source")
  awk -v expected="$expected" '
    /does not depend on any axioms$/ { count++; next }
    /depends on axioms: / {
      count++
      sub(/^.*depends on axioms: /, "")
      line=$0
      while (line !~ /\]$/ && (getline > 0)) line=line $0
      $0=line
      gsub(/[[:space:]]/, "")
      if ($0 !~ /^\[(propext|Classical\.choice|Quot\.sound)(,(propext|Classical\.choice|Quot\.sound))*\]$/) {
        print "Unexpected axiom report", $0
        bad=1
      }
    }
    END {
      if (count != expected || !count || bad) exit 1
      print count, "declarations checked"
    }' "$log"
done
printf 'Checking Checks/AuditAll.lean\n'
if ! lean -DautoImplicit=false -DwarningAsError=true Checks/AuditAll.lean >"$log"
then
  cat "$log"
  exit 1
fi
cat "$log"
# Count every implementation and proof module, including MAP and Solution.
# The separate Challenge and the check files are not part of this count.
expected=$(find MAP Algorithms -type f -name '*.lean' | wc -l)
expected=$((expected + 2))
if ! grep -Fq "in $expected project modules" "$log"
then
  echo "Expected $expected project modules. Check the imports in Checks/AuditAll.lean."
  exit 1
fi
for source in RevisedAudit ExtensionAudit ExtensionSolverAudit Examples FaceExamples AppendixExamples
do
  printf 'Checking Checks/%s.lean\n' "$source"
  lean -DautoImplicit=false -DwarningAsError=true "Checks/$source.lean"
done
printf 'Project checks passed.\n'
