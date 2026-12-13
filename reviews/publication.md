# Paper publication check

13 December 2026. [Issue 37](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/37). The [pre-migration texts](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/27733d1a56b7ea32445c153bcf0d6adaa49098dc) remain in the history. The [publication revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/e040db18d262f27cc244b9f16cf182bfbb8c40d3) contains all ten editable sources, the [local style](../papers/tlca.sty), build command and PDFs. The directory guides replace duplicate editions at their former paths. The root links directly to both files in each pair.

## Checks

- PASS. In a clean single-branch clone of e040db18d262f27cc244b9f16cf182bfbb8c40d3, set `DEJAVU_DIR` to the DejaVu 2.37 font directory as in the [build instructions](../papers/README.md). Ran `papers/build.sh` with Tectonic 0.17.0. All ten compiled in sequence. `git diff --exit-code` reported no changes. No proof or source file came from an ignored directory.
- PASS. Compared PDF text to the earlier texts with whitespace, typography and Markdown markup normalized. Checked the new clarifications on the two four-symbol papers separately. Checked the destination sets, including pinned repository paths and Lean line ranges. Links to related papers now open reading copies. External destinations were compared with the citations. This check does not test future availability of third-party sites.
- PASS. Rendered and inspected all 45 pages. Checked the theorem statements, rules, page order, symbols and footers. Rechecked changed pages. The link counts below are distinct destinations per paper.

| Reading copy | Pages | Destinations | Source |
| --- | ---: | ---: | --- |
| [branch](../lambda/branch.pdf) | 2 | 6 | [LaTeX](../lambda/branch.tex) |
| [ranks](../negative/ranks.pdf) | 4 | 12 | [LaTeX](../negative/ranks.tex) |
| [factors](../extensions/factors.pdf) | 5 | 20 | [LaTeX](../extensions/factors.tex) |
| [classification](../classification/classification.pdf) | 7 | 19 | [LaTeX](../classification/classification.tex) |
| [choice](../choice/choice.pdf) | 4 | 24 | [LaTeX](../choice/choice.tex) |
| [binary](../choice/binary.pdf) | 2 | 4 | [LaTeX](../choice/binary.tex) |
| [degree](../degree/degree.pdf) | 4 | 17 | [LaTeX](../degree/degree.tex) |
| [details](../degree/details.pdf) | 7 | 8 | [LaTeX](../degree/details.tex) |
| [packing](../packing/packing.pdf) | 6 | 16 | [LaTeX](../packing/packing.tex) |
| [four](../four/four.pdf) | 4 | 17 | [LaTeX](../four/four.tex) |

The [release record](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/37) tracks the default-branch hash, readback, checks and cleanup after integration. [Proof review](four.md) and [formal replay](../results/four.log) have separate scopes.

## Revision for issue 38

The [five-page SKI edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/28b2af2fd9d0826f9d5812f1ebd60a4f572ac907/four) adds the protected marker proof. A clean clone of 28b2af2fd9d0826f9d5812f1ebd60a4f572ac907 reproduced four/four.pdf byte for byte with `DEJAVU_DIR=/path/to/dejavu papers/build.sh four/four`. Inspected all five pages after rendering, checked the two new formulas in the extracted text, all 21 destinations against the TeX and all pinned local paths and line bounds. The other nine pairs match [the previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/beb6f588a9477c19d0cd72e2cb72b01066fb1c9a). The collection now has 46 pages. The [public record](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/38) tracks integration and readback.

| File | SHA-256 |
| --- | --- |
| [Source](../four/four.tex) | `a6fb6574895a27ba171719fe1b0da7a937280b43c2d47ffe9be9eb48a91b772c` |
| [Reading copy](../four/four.pdf) | `422dbe41e7a9d4c3038ebe764ddfed70c285f3a175fc6ac43cd242ece20dbe35` |
