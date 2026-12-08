#!/usr/bin/env bash
# Clean build with warnings as errors, source scans, axiom audit, demo run, line count.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

sources=(Godel.lean Demo.lean Recursion.lean Tower.lean Rosser.lean Main.lean)

# No dependencies: no `require` in the lakefile, no packages in the manifest, no Mathlib import.
if grep -qE '^\s*(\[\[\s*require\s*\]\]|require\b)' lakefile.toml; then
  echo "lakefile declares a dependency" >&2; exit 1
fi
python3 -c 'import json, sys; m = json.load(open("lake-manifest.json")); sys.exit(m.get("packages", []) != [])' \
  || { echo "manifest lists packages" >&2; exit 1; }
# Catch indented and `public`/`private`/`meta` imports too, and every module named on the line.
if grep -nE '^\s*((public|private|meta)\s+)*import\b' "${sources[@]}" \
    | grep -vE '^[^:]+:[0-9]+:\s*((public|private|meta)\s+)*import(\s+(Godel|Demo|Recursion|Tower|Rosser|Init))+\s*(--.*)?$'; then
  echo "import outside this repo (Init is implicit)" >&2; exit 1
fi

# No escape hatches anywhere in the source.
if grep -nE '\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*(private |noncomputable )*(axiom|unsafe|opaque) ' "${sources[@]}"; then
  echo "forbidden token in source" >&2; exit 1
fi

lake clean
lake build --wfail Godel Demo Recursion Tower Rosser demo

capstones=(
  Sexp.no_halting_decider
  Sexp.first_incompleteness
  Sexp.demoV_incompleteness
  Sexp.demoV_accepts_loop0
  Sexp.kleene_fix
  Sexp.quine_runs
  Sexp.rice
  Sexp.no_outputs_t_decider
  Sexp.tower_incompleteness
  Sexp.rosser_incompleteness
  Sexp.consistent_not_sound
  Sexp.sound2_consistent
)
audit=$(mktemp --suffix=.lean)
trap 'rm -f "$audit"' EXIT
{
  echo "import Recursion"
  echo "import Tower"
  echo "import Rosser"
  for name in "${capstones[@]}"; do
    echo "#print axioms $name"
  done
} > "$audit"
status=0; output=$(lake env lean -DwarningAsError=true "$audit" 2>&1) || status=$?
printf '%s\n' "$output"
[[ $status -eq 0 ]] || exit "$status"
# Allowed: no axioms, [propext], [Quot.sound], or [propext, Quot.sound]. Reject Classical.choice, sorryAx, etc.
for name in "${capstones[@]}"; do
  escaped="${name//./\\.}"
  line=$(grep -E "^'${escaped}' " <<< "$output" || true)
  if ! grep -qE "^'${escaped}' (does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|propext, Quot\.sound|Quot\.sound, propext)\])$" <<< "$line"; then
    echo "axiom check failed for ${name}: ${line:-<missing>}" >&2
    exit 1
  fi
done

lake exe demo
wc -l Godel.lean Demo.lean Recursion.lean Tower.lean Rosser.lean Main.lean
echo "check.sh: all checks passed"
