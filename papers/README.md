# Building the papers

Use [Tectonic 0.17.0](https://tectonic-typesetting.github.io/) and a POSIX shell. The first build can fetch and cache TeX packages. No separate system fonts, custom installation or hosted typesetting service are required.

[Download all editable sources](https://raw.githubusercontent.com/mhenglein/TLCA-10-uniform-universal-generators/main/papers/tlca-10-sources.zip) and extract the archive. From the extracted `tlca-10` directory or a repository checkout, run

```sh
papers/build.sh
```

To build just the short degree paper use `papers/build.sh degree/degree`. The script builds each article in a fresh temporary directory, with the shared [article style](tlca.sty) and [bibliography](references.bib). Tectonic runs the bibliography and cross-reference passes. The PDFs appear beside their sources at the same public paths. A fixed source date and sequential execution make repeated builds easy to compare. Use the same engine and TeX bundle when comparing bytes.

Each `.tex` file is the authoritative text. The typesetting uses the standard A4 article class, 11pt Latin Modern, 30 mm margins and semantic LaTeX. Some articles also contain their own bibliographic entries. There are no external figures. The archive includes the local support files, software citation and licence. It omits PDFs and the separate [Lean developments and evidence](https://github.com/mhenglein/TLCA-10-uniform-universal-generators#reproduce).

For a revision, follow the [publication standard](https://raw.githubusercontent.com/mhenglein/TLCA-10-uniform-universal-generators/main/AGENTS.md). Update the build list if adding a manuscript. Run `python3 papers/package.py` to refresh the archive, rebuild the extracted sources, compare PDFs and inspect every page. Keep the [reading copies and source links](https://github.com/mhenglein/TLCA-10-uniform-universal-generators#papers) current.
