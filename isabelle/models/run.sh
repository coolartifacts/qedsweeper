#!/bin/sh
# Usage: run.sh NAME FILE [PARTS]. Runs the check NAME of Checks.thy on FILE in PARTS
# processes, each reading the whole list and checking every PARTS-th state. Prints ACCEPTED
# only if every part accepts (theorem check_sound in Sweep.thy needs all parts).
set -e
here=$(dirname "$0")
code=$(find "$here/generated_models" -name '*.ML' | head -1)
[ -n "$code" ] || { echo "not built: isabelle build -e -d isabelle Models"; exit 2; }
# POLY: a Poly/ML binary to use; otherwise the one of the Isabelle installation.
if [ -n "$POLY" ]; then
  poly=$POLY
else
  isabelle=${ISABELLE:-$HOME/opt/Isabelle2026/bin/isabelle}
  home=$("$isabelle" getenv -b POLYML_HOME)
  poly="$home/x86_64_32-linux/poly"
  [ -x "$poly" ] || poly="$home/x86_64-linux/poly"
fi
# QS_MAXHEAP: heap limit of each part in MB, so that a part fails instead of taking the machine's memory.
heap=${QS_MAXHEAP:+--maxheap $QS_MAXHEAP}
n=${3:-1}
pids=""
i=0
while [ $i -lt $n ]; do
  { echo "use \"$code\";"; echo "use \"$here/check.sml\";"; } |
    QS_NAME="$1" QS_FILE="$2" QS_PARTS=$n QS_PART=$i "$poly" -q $heap --error-exit > "$2.part$i" 2>&1 &
  pids="$pids $!"
  i=$((i + 1))
done
ok=1
for p in $pids; do wait $p || ok=0; done
if [ $ok = 1 ]; then echo "ACCEPTED $1, $n parts"; else echo "REJECTED $1"; cat "$2".part* | grep -E "REJECTED|Exception|Fail|rror" | head -5; exit 1; fi
