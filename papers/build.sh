#!/bin/sh
# Build in isolation, one manuscript at a time.
set -eu
cd "$(dirname "$0")/.."
export SOURCE_DATE_EPOCH=1797120000
tmp=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-10-latex.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT TERM HUP
if [ "$#" = 0 ]; then
  set -- lambda/branch negative/ranks extensions/factors classification/classification \
         choice/choice choice/binary degree/degree degree/details packing/packing four/four
fi
for paper do
  base=${paper##*/}
  out="$tmp/$base"
  mkdir "$out"
  cp "$paper.tex" papers/tlca.sty papers/references.bib "$out/"
  (cd "$out" && tectonic --keep-logs --keep-intermediates "$base.tex")
  if grep -Ei 'Overfull|Missing character|Undefined control sequence|undefined (references|citations)|LaTeX Warning:|Package (hyperref|cleveref) Warning:' "$out/$base.log" ||
     { test -e "$out/$base.blg" && grep -E 'Warning--|error message' "$out/$base.blg"; }; then
    echo "Check typesetting in $paper.tex" >&2
    exit 1
  fi
  cp "$out/$base.pdf" "$paper.pdf"
done
