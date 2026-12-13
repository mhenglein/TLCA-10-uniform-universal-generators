# Building the papers

Each paper is editable LaTeX. The shared [style](tlca.sty) sets the fonts, colours, page numbers and link footers. The bibliography and links are inline. No separate bibliography, figures or network calls to a typesetting service are needed.

Use [Tectonic](https://tectonic-typesetting.github.io/) 0.17.0 and DejaVu 2.37 Sans and Serif, regular and bold. Run from the repository root. The first run may fetch TeX packages. The [build script](build.sh) processes the files in sequence and writes each PDF next to its source.

```sh
export DEJAVU_DIR=/absolute/path/to/dejavu
papers/build.sh
# Or rebuild just the short degree paper
papers/build.sh degree/degree
```

For the exact fonts used here, extract [Debian's font package](https://deb.debian.org/debian/pool/main/f/fonts-dejavu/fonts-dejavu-core_2.37-6_all.deb) without installing it. With curl, shasum and dpkg-deb available, run the following in the repository root.

```sh
work=$(mktemp -d)
curl -fsSL https://deb.debian.org/debian/pool/main/f/fonts-dejavu/fonts-dejavu-core_2.37-6_all.deb -o "$work/fonts.deb"
echo "8892669e51aab4dc56682c8e39d8ddb7d70fad83c369344e1e240bf3ca22bb76  $work/fonts.deb" | shasum -a 256 -c - &&
dpkg-deb -x "$work/fonts.deb" "$work/fonts" &&
DEJAVU_DIR="$work/fonts/usr/share/fonts/truetype/dejavu" papers/build.sh
```

## Updating a paper

Edit the `.tex` file directly. It is the sole paper source. Keep the PDF as the primary reading copy and the short directory guide for navigation. Give a working paper its actual scope and list any proof gaps. Check the displayed page count, references and symbols, inspect the new pages and commit both files. Add direct source and PDF links to the [paper list](../README.md#papers). The proof checks are separate. See [Lean verification](../weak/README.md) and [the lambda note](../lambda/branch.pdf).
