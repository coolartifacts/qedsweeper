#!/bin/sh
# Runs a checker generated from Isabelle: check.sml (class states) or check_pairs.sml
# (pairs, argument: check_pairs). Settings: see the .sml file.
# Build once with: isabelle build -e -D isabelle   (writes isabelle/generated/)
set -e
here=$(dirname "$0")
code=$(find "$here/generated" -name '*.ML' | head -1)
[ -n "$code" ] || { echo "not built: run isabelle build -e -D isabelle"; exit 2; }
# POLY: path of a Poly/ML binary, for machines without Isabelle.
isabelle=${ISABELLE:-$HOME/opt/Isabelle2026/bin/isabelle}
poly=${POLY:-"$("$isabelle" getenv -b POLYML_HOME)/x86_64-linux/poly"}
driver=${1:-check}
{ echo "use \"$code\";"; echo "use \"$here/$driver.sml\";"; } | "$poly" -q --error-exit
