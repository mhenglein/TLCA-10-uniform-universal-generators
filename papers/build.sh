#!/bin/sh
# Run one TeX process at a time. Give each input a fresh directory.
set -eu
cd "$(dirname "$0")/.."
fonts="${DEJAVU_DIR:?Set DEJAVU_DIR to the DejaVu 2.37 font directory}"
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
  cp "$paper.tex" papers/tlca.sty "$fonts"/DejaVuSerif.ttf "$fonts"/DejaVuSerif-Bold.ttf \
      "$fonts"/DejaVuSans.ttf "$fonts"/DejaVuSans-Bold.ttf "$out/"
  (cd "$out" && tectonic --keep-logs "$base.tex")
  if grep -E 'Overfull|Missing character|Undefined control sequence|undefined references' "$out/$base.log"; then
    echo "Check typesetting in $paper.tex" >&2
    exit 1
  fi
  cp "$out/$base.pdf" "$paper.pdf"
done
