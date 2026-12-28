#!/bin/sh
# Run from the package root with the locked dependencies available.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test -f Grid.lean
test -f lake-manifest.json
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake --wfail build Grid.Main.Criterion
lake --wfail build Grid.Main.Yan
lake --wfail build Grid.Main.CorollaryA Grid.Main.Results Grid.Classes.Results
lake --wfail build
lake build
lake env lean -DwarningAsError=true Grid.lean
out=$(mktemp -d "$PWD/.lake/L00.XXXXXXXX")
printf 'Outputs in %s\n' "$out"

list="$here/declarations.tsv"
lake env lean -DwarningAsError=true "$here/Inventory.lean" > "$out/inventory.raw"
LC_ALL=C sort "$out/inventory.raw" > "$out/inventory.tsv"
awk -F '\t' 'NR > 1 {print $4 "\t" $5}' "$list" > "$out/list.raw"
LC_ALL=C sort "$out/list.raw" > "$out/list.tsv"
cmp "$out/list.tsv" "$out/inventory.tsv"

for kind in public generated; do
  awk -F '\t' -v kind="$kind" '
    function finish(  j) {
      for (j=1; j<=n; j++) print "#print axioms " names[j]
      n=0
    }
    BEGIN {
      print "module"
      print "import Grid"
      if (kind == "generated") print "set_option linter.auxLemma false"
    }
    $1 == kind {
      if ($2 != block) {
        finish()
        block=$2
        if (kind == "public") print "set_option pp.funBinderTypes " $3
      }
      names[++n]=$5
      print "#check " $5
    }
    END { finish() }
  ' "$list" > "$out/$kind.lean"
  lake env lean -DwarningAsError=true "$out/$kind.lean" > "$out/$kind.log"
done

lake env lean -DwarningAsError=true "$here/Examples.lean"
lake env lean -DwarningAsError=true "$here/Davies.lean" > "$out/author.log"
lake env python3 -I "$here/dependencies.py" "$out" > "$out/dependencies.tsv"
LEAN_NUM_THREADS=1 lake env leanchecker -v Grid PlaneCompletion > "$out/kernel.raw"
LC_ALL=C sort "$out/kernel.raw" > "$out/kernel.sorted"
cd "$out"
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c "$here/expected.sha256"
else
  shasum -a 256 -c "$here/expected.sha256"
fi
