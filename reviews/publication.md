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

## Response tests and degree comparison

13 December 2026. [Eleven-page edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/2d86c9d4de69bfcf7fd0be3149f69e9ca6c23dd5/four). [Issue 39](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/39) integrates [40](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/40), [41](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/41), [42](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/42) and [43](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/43). The seven-page intermediate version covered the three new Lean modules. The final four pages give ordinary arguments. Previous PDFs, including degree/degree.pdf, are unchanged outside four/.

From a clean public clone at 2d86c9d4de69bfcf7fd0be3149f69e9ca6c23dd5, `DEJAVU_DIR=/path/to/dejavu papers/build.sh four/four` returned success and left a clean checkout. Tectonic 0.17.0 used DejaVu 2.37 and the tracked style. The final PDF is 101,772 bytes. Its SHA-256 is `095792788d2a9dced0e7078bba6eb2d233e2f3cbfc6b1505fb390ce44dc1f366`. The source has SHA-256 `fceef956a7eefbca0c7b0e0b65ff387ad46313a908b3ae814742a2a43c288607`.

Inspected the rendered pages as the edition grew, including the amended simulation and the new finite-factor proof. Checked all eleven page numbers, the main formulas, the 39 distinct destinations against the LaTeX, and every pinned path and line bound. The other nine pairs are unchanged from [c5f749f](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/c5f749fe6ad0bfc607623183fada9053691fdf11). The ten reading copies total 52 pages. The integration issue records the final public commit, checks and readback.

## Journal edition, 13 December 2026

The [edition at ddeb0b7](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/ddeb0b76ecbb642b4c628fad34c8882f0d6886d1) supersedes the [previous reading copies](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/9e96c259496b2cd1bf03220e927522a91d690e4e). [Issue 45](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/45) records public readback and the final integration revision. The old build commands above describe past versions. Use [the current guide](../papers/README.md) and `papers/build.sh` for this edition. The ten sources use an 11pt A4 article class, Latin Modern and one shared bibliography. The journal rules apply to subsequent revisions in [AGENTS.md](../AGENTS.md#publication-standard-for-all-manuscripts). The prior document credit and software citation are retained.

### Mathematical comparison and independent readings

The two read-only reviews are separate Codex readings. They are not external peer review. [A048](../research/approaches/A048.md) read the question and manuscripts before opening any proof code. [A049](../research/approaches/A049.md) compared the definitions, quantifiers and formal coverage. The integrator owns this report. Draft concerns are retained here because these versions should not be used for theorem statements.

- The lambda paper keeps the single initial redex, literal cycle, use of beta paths for beta-eta, and Peng's priority. The rank paper preserves the erasing markers and makes the repeated-hole corollary separate. The finite-factor paper still requires a common local reduct. Its result concerns conversion classes of factors, not equality of the literal factors.
- In the [classification draft](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/071d3a8d340fe653d54336a1e15da221428df4c5) an idle wrapper was described as dark. The reader objected. The final slot lemma stops before arguments are fed and uses the idle wrapper. Universality supplies a dark translated term separately. Projection needs one matching state on the source run. The comparison transports focus backwards at matched states. The forward statement requires the high-index bound. Each large focused index lifts separately. We also restored the stability and confluence steps for guarded deletion and examples.
- A ground-rule draft extended the two-leaf subtree observation too far. A rule producing `(B C) (D E)` need not let any symbol reach `B C`. The corrected general argument uses a finite pool of subtrees of rule bodies and descends to a subpattern retaining a hole. The second reading accepted the corrected scope of the idle wrapper, projection, marker lift and ground argument. The exact small count keeps its two-leaf hypothesis. Empty alphabets, repeated holes and free fixed parts are addressed independently of the one-hole question.
- In the [computation draft](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/63e852919dabb331cd80e1f263564b284240d09a), the return from the compiler, a bracket application and the supplied input needed correction. We checked `f (([x]a) z)`, the return to F and the supplied `E V I`. We restored the zero-cost case for F, the explicit local mass inequality and discount, and the citation to Marks for Post's theorem. The reader rechecked the corrections. The four-symbol proof still allows changing ordinary rules. Its history argument remains on paper.
- The switch paper combines the former Sections 8 and 9 in Section 8. Sections 10 and 11 of the earlier paper are now Sections 9 and 10. The revised Section 10 includes the annotated substitution argument requested on review. Section 11 gives [C044](../research/claims/C044.md) and [C050](../research/claims/C050.md). The [separate review](four.md) covers these paper arguments and their limits. The formal inventory is in Section 12. Section and page references in current records were updated. Dated accounts of earlier releases refer to those releases.

### Clean builds and checks

With Tectonic 0.17.0, start from [9493f1c](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/9493f1c7d2761ce95da8787935f3bfab14494fb7) in a clean shallow clone. Regenerate the 17-file zip with `python3 papers/package.py`. Run `papers/build.sh`, compare the tracked copies, then unzip the archive in a fresh directory and run the same command in `tlca-10`. Both builds of all ten papers matched byte for byte. One intermediate TeX pass reported a long line in the rank verification paragraph. Its final log was clean. We rewrote that paragraph and added the switch corollary. A fresh clone at 370fa024f94783e0f9754433a522dcdcdbebb086 and its newly extracted archive reproduced both changed papers with `papers/build.sh negative/ranks four/four` without warnings. The eight other sources, corresponding PDFs and all build inputs were unchanged. The final review requested explicit unary inclusion and closure of darkness under application. Another clean clone and its standalone archive at ddeb0b7 both reproduced the single changed switch PDF without warnings. The archive itself regenerated identically.

Rendered and inspected every page. Across the last corrections, comparison of the rendered images identified page 4 of the rank paper and pages 1, 12 and 13 of the switch paper as the only changes. Inspected those pages again. Poppler extraction and pypdf checks covered numbering, paper size, title and credit, missing text, references, destinations and the disclosure. All 165 previous destinations counted once per article survived. The new total is 210. Checked 94 distinct pinned repository paths and 61 line bounds against Git objects, with HTTP readback of the 14 other distinct base URLs. The counts below distinguish destinations within a paper.

| File | Pages | Links | PDF SHA-256 |
| --- | ---: | ---: | --- |
| [choice/binary.pdf](../choice/binary.pdf) | 3 | 7 | `460c7fb1a7995f49bc4eadb35b7a9cd56a8c0ac6ca537737705a0e706fa75dff` |
| [choice/choice.pdf](../choice/choice.pdf) | 6 | 29 | `346ad9b07a62c453a1e25cfa68e8311ff97bf936bf935224e370a0877fcd5538` |
| [classification/classification.pdf](../classification/classification.pdf) | 9 | 24 | `0190ced8df7f58e34eee398726406b08e4cb4fceb6a9a7a6a0c260572c8f64e2` |
| [degree/degree.pdf](../degree/degree.pdf) | 6 | 22 | `54e1b6b5a0f86aed52425d9c3d11e4d0a509a2978b3ed6dc77d895e80222df54` |
| [degree/details.pdf](../degree/details.pdf) | 8 | 13 | `642aee00a10187407a67977fa6bd87f739da3f614bc2896e76432f30e48208a3` |
| [extensions/factors.pdf](../extensions/factors.pdf) | 6 | 24 | `954fd6d2269c750526e929633e2efda0145a3d28b60ac3d0e58e83abe2689b1c` |
| [four/four.pdf](../four/four.pdf) | 13 | 44 | `27f6c0e4b67346b8fd5b1d14f4f4f380e05fd9b7f0d51c5c9b4fe5819684502d` |
| [lambda/branch.pdf](../lambda/branch.pdf) | 3 | 8 | `f90e755242930152b52874dacb4281d2118d09c23b5d33c6e3565e849f2f3717` |
| [negative/ranks.pdf](../negative/ranks.pdf) | 5 | 18 | `00e9b7ab5f6d18d0f9ec110fb1db36e564231c76a95fb1b2fc2c07b14768c581` |
| [packing/packing.pdf](../packing/packing.pdf) | 6 | 21 | `7b805df0ab7330c1c35085e8f472382c065b9b2ad12af3fb8d19135f2768f8c2` |

The [standalone archive](../papers/tlca-10-sources.zip) has SHA-256 `f337b02e1c3ff28d78c64420601d309cf8cd16156719acfacd901301ffa7d00f`. The total is 65 pages. `python3 choice/check_binary.py` checked all 1,024 small tables. `python3 packing/check.py` checked the five histories and negative controls. These computations test specific statements. The degree results use the mathematical proofs.

Lean inputs and verification scripts did not change in this edition. See the [326-root inventory and replay](../results/response.log). No new kernel run or mechanization of the two-copy result is claimed by the publication checks. The integration issue lists the clean reproduction receipt and GitHub results.

## Two further switch theorems and a new audit

13 December 2026. [Artifact revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/f3cb3a246e943b055968df908bec4505f7328e20) for [issue 51](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/51), [issue 52](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/52) and [issue 53](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/53). [Updated paper](../four/four.pdf) · [LaTeX](../four/four.tex) · [Independent readings](four.md) · [New kernel replay](../results/carrier.log).

* From a clean public clone, `python3 -B papers/package.py` and `papers/build.sh` reproduced the archive and all ten PDFs with no tracked change. In a second directory the extracted standalone sources built all ten PDFs identically. Both serial builds finished without warnings.
* The SKI paper now has 17 pages. Rendered and inspected all 17. Sections 1–11 retain the earlier results and page references. Sections 12–13 give the two new arguments. Section 14 distinguishes the finite controls, Lean statements and paper proofs. The [other nine pairs](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/aaf4bb8a2878fb67c19474414fe4edbcf8a840bc) are byte-identical. The collection now has 69 pages. All previously embedded external destinations remain, with 218 destinations summed over the ten PDFs, including 52 in the revised one. Checked 97 distinct pinned paths and 68 line ranges.
* SHA-256 for the revised TeX is `6b215799b6cf9d0f512c56cf4ac32c30e68e06f1e6cd749663a4ae57a11db093`. The PDF is `28221e0d00954196a5969fd6125d329ce78e08b6aecbd348de838cbff9e63fec`. The 17-file [standalone archive](../papers/tlca-10-sources.zip) is `4a1b67a93330e9ec276effa42026a1880b8b9df31389584e6e2b76add0148bd6`.
* The [proof commit](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b138054494495bf433b26aa2011775128424eff3) has the identical formal inputs. Its fresh two-thread replay passed the exact axiom and name checks and both kernels. The [experiment](../experiments/records/E051.md) is a separate finite check. See the three linked issues for the main-branch SHA and live readback.

## One fresh argument and several saved inputs

13 December 2026. [Full build](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/94e6196d5f7b14f4620a205bf3aa29a65da3905d) and [revised source and PDF](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/649d35e1a9715e7c6bf2150a0f7ab7d692141f1c) for [issue 54](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/54) and [issue 55](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/55). The [working paper](../four/four.pdf) now gives the obstruction in Section 14. Its 22 pages were rendered and inspected. The preceding sections retain the results and page links of [the previous release](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/1e59f108373b23be04b0b274b1ce12121330db02). Section 12 makes the box direction and abstraction argument explicit. Section 13 records that the remnant is closed. Section 15 separates the new paper proof from the checked ordinary lemmas.

The ten papers now total 74 pages. For the full build a clean public clone regenerated the archive, built the ten manuscripts in sequence and showed no tracked change. A separate build from the extracted archive reproduced all ten PDFs byte for byte. The later proof clarification altered only `tlca-10/four/four.tex` inside the archive. The revised archive regenerated exactly in a fresh public clone. The revised paper reproduced identically both there and from the new standalone archive. Only pages 17–22 changed and all six were inspected again. There were no build warnings. The nine other papers are unchanged. Previous link destinations were retained. The ten PDFs have 222 destinations summed by paper, including 56 in the revised one. Checked 100 distinct pinned repository paths and 70 line ranges. No Lean file or verifier changed since [the last replay](../results/carrier.log).

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `e5c237b84c84c8ff30842a71fe684852d77ee33100789eeec913ce0b8b119163` |
| [PDF](../four/four.pdf) | `3b4a1da5fd58f319453d0a51a2facb088ad97cb940b487e46890cbf3f0fb759a` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `cc7f0590740277a82b0b5bdbcf2934ed5043aba17c1d232ba1925ea600148a1d` |

## Returning prefixes and the two finite tests

13 December 2026. The [revised switch paper](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/ca4733f0713ef7083a20bc87dca5b00baad78ad8/four/four.tex) adds Sections 15 and 16. It retains the results and page links through Section 14 of [the earlier edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/fe18b1b1824dfef5d38d7b5dcab30552fafa7035). Section 15 answers the former question about necessity. Section 16 gives a different necessary condition, with a counterexample to sufficiency. Section 17 separates the checked construction and machine equivalences from the paper proofs. The only edited manuscript is [the switch paper](../four/four.pdf). All 29 pages were rendered and inspected. On comparison with [9d16bae](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9d16bae9cc64b9d554211d08972f7106b9efd372), pages 1–24 had identical images. Pages 25–28 were checked again at 52314eb. After adding Lemma 16.5, pages 1–25 were identical to that revision. The changed pages 26–29 were re-inspected.

The manuscripts at 9d16bae, 52314eb and the [final revision at ca4733f](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/ca4733f0713ef7083a20bc87dca5b00baad78ad8) each reproduced in a fresh public clone. For each, regeneration gave the committed archive and a second build from its extracted sources gave the same PDF. No warnings appeared. Run `python3 papers/package.py` and `papers/build.sh four/four` from the project root. The archive differs from the prior release only in `tlca-10/four/four.tex`. The nine remaining papers and all shared build inputs are unchanged from their clean builds.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `255f198219f6aa1143e709049451ee4f27024c4a72c5b9b53d9e7cfbcdcf8a1e` |
| [PDF](../four/four.pdf) | `2abf6094d37d743967241cb7367e277df39945418cabc2f8234aae30e3ff714a` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `1af94780d914085be3ad2949106c1205c90699d379918e25ed3fb77527acc69b` |

The ten reading copies have 81 A4 pages and 231 link destinations summed by paper. The revised paper has 65. All previous explicit link destinations were retained. Checks covered metadata, page numbers, missing characters, unresolved references, 104 distinct pinned Git paths and 78 line ranges. See [review](four.md), [Lean replay](../results/register.log) and the [public build commands](../papers/README.md).

## Arbitrary filters

13 December 2026. [Section 17](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/8c014c2ebf101a33f4cf2d2ab3d60029990e8de1/four/four.pdf#page=27) adds the decoder, the comparison at finite depth and the full negative argument for the specified update. It removes the filter promise for this family. It uses the earlier finite factor and slot bounds. [Theorem 17.2](../four/four.pdf#page=28) is an ordinary proof. The three finite head paths have a separate [replay](../experiments/records/E061.md). [Section 18](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/8c014c2ebf101a33f4cf2d2ab3d60029990e8de1/four/four.pdf#page=32) gives the scope of the [new Lean checks](../research/claims/C062.md), including a proof of the delayed slots independent of the counts.

The [LaTeX revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/8c014c2ebf101a33f4cf2d2ab3d60029990e8de1) retains the results and page links through Section 16 of [the preceding release](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/4ef279de0dca5717a9c850c261e4fa46130d2878). Rendering all pages gave identical images on pages 2–26. Re-inspected the revised abstract on page 1 and pages 27–34, including the displayed substitutions and argument counts. The ten papers now total 86 A4 pages and 240 link destinations summed by paper. The switch paper has 74. Previous explicit destinations were retained. Checks covered 108 distinct pinned paths and 85 line ranges, metadata, glyphs, page numbering and references.

Both the [first edition of Section 17](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/f2d954a3022bc293bbddb85cad8f4102aa253d92) and the expanded proof were built from clean sources. The change between them affected the images of pages 28–34 only. All seven were re-inspected at [48305e1](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/48305e1613500db59711bed9263d276f5d479a54). A final clarification of the substitution invariant at 8c014c2 changed only page 29. We inspected that page again and repeated the clean and extracted builds. In each clean public clone, `python3 papers/package.py` followed by `papers/build.sh four/four` gave byte-identical archive and PDF. A separate build from the extracted archive reproduced the PDF again. No build warnings. The only changed archive entry is `tlca-10/four/four.tex`. The other nine manuscripts and shared files retain their verified builds.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `29b9659733f4a8e6b54f8f035a4b1958cbb92593b1b0fdc6cbd71c698914cc46` |
| [PDF](../four/four.pdf) | `4ff7c708d9721b101fbdb22e48fd0efa4bdcc232099fb279fb97ffffdbe7c8a5` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `41f9fc45e573677bbbba641aee1471a31719048369b5b279fd67d5c830ea8af8` |

## Several stored values

13 December 2026. [Section 17.4](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/99b3e16584c8ae27a180172e495b6c4003ab5d5a/four/four.pdf#page=32) extends the comparison to simultaneous filtered updates. [Source](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/99b3e16584c8ae27a180172e495b6c4003ab5d5a/four/four.tex) · [Two-slot replay](../experiments/records/E063.md). The new theorem is on paper. The single-filter decoder and head projections retain their [audit](../results/filtered.log). No formal source changed.

Against [5772fb8](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/5772fb8cb6470cae1919e56ef81cc3129a07a128), only the abstract, the new subsection and the verification paragraph changed in the manuscript. The first three subsections, including the substitution invariant and all quantifiers in the earlier results, stayed intact. Section 18 now begins on page 35. Rendered all 36 pages and compared with the previous edition. Pages 2–31 have identical images. Inspected page 1 and pages 32–36, including the block display, case distinction, page transitions and references. Across ten papers there are now 88 A4 pages and 240 link destinations counted by paper. No earlier destination was lost. The checks covered 108 pinned paths and 85 line ranges, metadata, glyphs, page numbers and references.

[Public revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/99b3e16584c8ae27a180172e495b6c4003ab5d5a) passed the clean-clone build with `python3 papers/package.py` and `papers/build.sh four/four`. Both files were byte-identical. The extracted standalone source rebuilt the identical PDF with no warnings. Only `tlca-10/four/four.tex` changed in the archive. The other nine sources, the build files and their verified PDFs remain unchanged.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `bc9beb649199baba868e74d6f1f35b6201bd2488d4285cb614db40b76b4b8db5` |
| [PDF](../four/four.pdf) | `bbe8a5c8244f7c77dc8a94ed63d3451a860c8596928eb017ed344a7c8e434999` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `2aecdc8665cad889a8c5e22e3f277cbc9ff83721b7bfad2e9cb192b44775414b` |

## Late inputs and a copy of the competing program

13 December 2026. [Section 18](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/ac657ff256ba91335736cfd4dd80a6cde50ed2f6/four/four.pdf#page=35) and the [revised source](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/ac657ff256ba91335736cfd4dd80a6cde50ed2f6/four/four.tex) add the late-argument test, a promise for each primitive and the separation for every responding branch. [Independent readings](four.md) distinguish the ordinary projection argument, the more general claim in the paper and the stronger local assumptions in the [formal proof](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3da7dd5611c3caa2377b3a8bd45dd756a7d35ef0). The latter checks the two encoded switches. The earlier results, the authorship and credit to Peng remain unchanged.

Compared with [96f8830](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/96f88307f7a3162215b4fdd3ace8cb94b60f3057), only the abstract, new section and verification discussion changed in the paper. The previous verification section is now Section 19, page 39. An intermediate edit truncated a local source read and failed to compile. We restored the exact committed source, applied only the intended changes and checked the complete diff. No truncated file was committed. Rendered all 41 pages. Pages 2–34 are visually identical to the previous version. Inspected page 1 and pages 35–41, including the two page transitions in the new proof, displays, references and declaration links. The ten manuscripts total 93 A4 pages with 252 link destinations counted by paper. No previous destination was lost. Checks covered glyphs, metadata, references, 114 pinned paths and 97 line ranges.

The [clean checkout](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/2f24825cdf15c91aa8c7fa0f9c54a2fe14869201) and its independently extracted archive rebuilt all ten PDFs identically with `papers/build.sh`. After the formal reader clarified the safety assumptions, [the final revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/ac657ff256ba91335736cfd4dd80a6cde50ed2f6) changed only `four/four.tex` in the archive. Rebuilt that manuscript with `papers/build.sh four/four` from a new public clone and its extracted archive. Rebuilding the package with `python3 papers/package.py` and compiling both copies produced identical bytes without warnings. Rendered every page again and inspected all changes. The only pages changed by this last revision were 37–41.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `7131b87f7f63f8a51dc70810b855bc766e7abffd0071bc85a0c37ce8d0442bea` |
| [PDF](../four/four.pdf) | `50b7cae062104d1e1919d7861869964e5892cd7cfd2938f1af31dbd963e9551d` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `5ab0ff716bd7812476d80f7aba1359e6bd551aa192bb7f3aa74ca98ea4e8ebd6` |

## Simultaneous estimates in the finite factors paper, 13 December 2026

Compared [8b7879a](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/8b7879a05c92fffb9cd336802b5605242e4824ee/extensions/factors.tex) to [a46924d](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/a46924d5fec0f3472e409c773820f54a03fded6e/extensions/factors.tex). The revision extends the abstract and introduction, adds §§3.2–3.3 on pp. 4–6, clarifies the limit in Example 4.1 and updates the verification section. The earlier statements, proofs, citations, author line and scope of Peng's result remain. See the [paper review](extension-paper.md) and [formal readback](factors.md).

Rebuilt `papers/build.sh extensions/factors` from a clean clone and from the extracted source archive. The PDFs were byte identical. Regenerating the package with `python3.12 -B papers/package.py` gave the same bytes. Only the factors source changed inside the archive. Inspected all nine rendered pages for spacing, line breaks and transitions. No overflow, missing glyphs, unresolved references, missing citations or significant warnings. Across all ten papers the checks covered 96 A4 pages, 260 link destinations counted by paper, including 32 here, and 117 pinned paths with 104 line ranges. No old link target was lost.

| File at a46924d | SHA-256 |
| --- | --- |
| [LaTeX](../extensions/factors.tex) | `5276acf4bbb4400fc967b09f4b585441f76548ccc4ba6964369574d3a52744e3` |
| [PDF](../extensions/factors.pdf) | `f3f5dce1e1cbefee8e4c78c5c9db5018ce415ee99b875452ae1c4c45b77d3cfa` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `6e69171990fd21b0d1de2cdaddb1cb457b3c213501ee30dc010c57dc4c0c5ca8` |

## Live calls and ordinary iteration, 13 December 2026

Compared [a48021f](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/a48021fe4cddc06ca823c23cfb110a1848863723/four/four.tex) and [3c981b8](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/3c981b811b0d9d1384dd5e96a6aad90316126d2a/four/four.tex). The abstract adds the two new statements. The body of §§1–18 is unchanged. Sections 19–20 give the proofs, examples and limits. The verification section moves to §21 and records the 39 additional roots, paper-only arguments and finite tests. All former theorem destinations in the reading guide were checked, including the link to verification, now p. 45. Authorship, scope, references and existing proof links are retained. [Readings](four.md).

`papers/build.sh four/four` reproduced the committed PDF byte for byte in a clean clone and an extracted standalone archive. Rebuilding the archive with `python3.12 -B papers/package.py` changed no bytes. Only the working paper source differs inside the package from a48021f. Inspected the 47 rendered pages, in particular the delayed applications, aligned bracket and page transitions. No significant warnings, missing glyphs, unresolved references, undefined citations or overflow. Across the ten papers the checks covered 102 A4 pages, 264 link destinations counted by paper, 90 here, 121 pinned paths and 105 line ranges. No old external target was lost.

| File at 3c981b8 | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `4a0419a1292e740953e99d87941cc2f25857b2df9177edd765f094752b43850f` |
| [PDF](../four/four.pdf) | `e95815be59ae8dff330564bf919619a8926d847c838e48c86e41b0afe20a85a2` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `684bcee2efba1a712af5454f78d8e9f2f04e60e74235b996914a070b9c83a822` |

## Fixed iteration and the checked equivalence, 13 December 2026

The [source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/38cde5d0b13ee74179b43c0bbfe06d58a5e43767) adds §21 and updates the verification section. Compared with [the prior release](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1ca29730ea6033cb4e29190102916892bc5381e8), all 44 initial pages render identically at a 560-pixel long side. The diff preserves the entire proof of §20. Inspected all 49 pages. The new statements and proofs occupy pp. 45–47. Section 22 starts on p. 47. [Mathematical review](four.md).

A clean public checkout and the separate extracted ZIP both rebuilt the PDF byte for byte with `papers/build.sh four/four`. No warnings. The source package reproduced with `python3 -B papers/package.py`. Its only member with new content is four/four.tex. The other nine papers retain their earlier clean builds. All ten PDFs have 104 pages in total. The check found 273 distinct external destinations when counted per paper, no lost source links, valid metadata and page numbers, 126 pinned file paths and 113 line checks. No unresolved references or missing glyphs.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `d04e77be6374f424624a146bada099f52c87b707a3a53c958d865a065e398a91` |
| [PDF](../four/four.pdf) | `6b7507336cd47616b68db42ea6122cbcd2c148a0c084cc0e6f50fe44379dc9b4` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `a5802276fac15c279e9f94238fa732c8bab6209b9a7c6691b4abedb17b424057` |

## A supplied fixed point, 13 December 2026

[The manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/a1303d6b0990b727e0b0b80462ed941b92d738c0) adds §22 and updates the verification section, which starts on p. 49. The source comparison against [the previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b9b24c1da38706365268e2badedfba62f8394425) leaves §§1–21, authorship, bibliography, disclosures and all declaration links unchanged. Inspected all 51 rendered pages. The first 46 were also compared at a long side of 560 pixels with no pixel differences. The proof continues from the progression on p. 47 to the search and its join on p. 48. Reinspected pp. 47–51 after the reader's clarifications. Checked displays, breaks, theorem references and the start of §23. See [the mathematical review](four.md).

From a fresh public checkout, `python3 -B papers/package.py` and `papers/build.sh four/four` reproduced the archive and PDF. The same command on the separately extracted archive produced the identical PDF. No warnings. The only changed archive member is four/four.tex. The other nine papers retain their previous clean builds. Checks on the ten reading copies covered 106 numbered A4 pages, 273 destinations counted by paper, all previous source links, 126 pinned paths and 113 line ranges. No lost links, missing glyphs or unresolved references.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `a2467fabfeff2e2a6f900d08207b0388134e32d8bbd649092a8af56c392fc28a` |
| [PDF](../four/four.pdf) | `fb463ab06986a966b36b80a1c2c7e2147e7c538d576e1596d7a2ef227c2050b8` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `8ecb8e1d824332126b41f0ee536076c5829d76a95941f899916d8d26cd6ae991` |

## Theorem 23.1, 14 December 2026

Compared [the revised manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/2fdd34682f6569cc6c4ff08c23524ea1730c84db) with [the preceding edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/664d5923cc889bd6c69ffb9d27f9db8f0fc3ef2f). The date and abstract change, §23 is new and the verification section now starts on p. 52. The previous §§1–22, authorship, disclosures, bibliography and declaration links remain intact. Inspected all 54 rendered pages. Pages 2–48 also matched the previous rendering pixel for pixel at the comparison size. Rechecked pp. 49–54 after [the two readings](four.md). The reset examples now precede the theorem, which starts on p. 50. Checked alignment in the head paths, displayed formulas, article references and the page transitions into §§23.3 and 24.

In a fresh public checkout at 2fdd346, ran `python3 -B papers/package.py` and `papers/build.sh four/four` with Python 3.12.5 and Tectonic 0.17.0. Repeated the latter on the extracted archive. The archive and both PDF builds matched byte for byte, with no warnings. Only four/four.tex changed inside the archive. The other nine manuscripts and their clean build evidence are unchanged. Across ten papers checked 109 numbered A4 pages, all old source links, 273 PDF destinations counted by paper, 126 pinned paths and 113 line ranges. No lost links, unresolved references or missing glyphs.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `bfc0286e35d12f473b205452116a57a67693b2ac7dea5c51bbfc7a1240ba6469` |
| [PDF](../four/four.pdf) | `de00e81360dd12ccd20fcc369bc6ba1a57ac6bbd4ce9381eec881a5eaa91a7b2` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `4de05c70b0fbfe75c7757fbcd8e5bfd491e40d2e9c58587c7b85a34086838cc6` |

## Finite threshold, 14 December 2026

Compared the [new manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/64460c0e43d829db76b6abd3a1fd746bb885529c) with [the last edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/bfeea590f49a3193676bf8d318b5986c26710b23). The abstract and §§20–22 update the status of recurrence. The sparse reader works without knowing a gap bound. Section 24 now proves the threshold and the degree for both clock families. The early lower bound, conditional comparison, diagonal implication, unresolved literal-cycle question, all previous proofs, author credit, disclosures and sources are retained. The verification section moves to p. 55. [Mathematical review](four.md).

Rendered and inspected all 57 pages. Compared the first 51 with the previous edition at long side 560 pixels. Only pp. 1, 43, 45 and 47–49 differed. Checked the statements, formulas, breaks and transitions throughout pp. 52–57 again after clarifying the two limits in §24.2. Across the ten PDFs checked 112 numbered A4 pages and 283 outgoing destinations counted by paper. All prior LaTeX source destinations remain. All 132 pinned paths and 122 line ranges checked. No missing glyphs, unresolved references or warnings.

A fresh public clone at 64460c0 with Python 3.12.5 and Tectonic 0.17.0 ran `python3 -B papers/package.py` and `papers/build.sh` for all ten manuscripts. No Git differences. The only changed archive member was four/four.tex. Built that article again with `papers/build.sh four/four` in the independently extracted archive. The PDF bytes matched.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `4ad6ca2ae49d13464f169326726d333ce8f5e7e07d06c9335ee644d86c958c95` |
| [PDF](../four/four.pdf) | `b2c7b7ddc11f81e39af99be06f4efaaf0a22025f140e38a5c4158666c3996b8e` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `0ed4609edbc39d06ba5642fb9f0a7df339df7fcd81de99619daed74a036512a7` |

## Finite observations, 14 December 2026

The [article revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/a2e58e679666286b14bb5ca1c08c269a61732c7f) adds §25 to [the previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/f3844537d4ee092dcebac7d77107918205e264eb). Earlier statements, references, verification links, credit and disclosure remain. Section 26 starts on p. 57. [Mathematical review](four.md).

Rendered and inspected the 59 pages. The first 54 match the earlier edition pixel for pixel at long side 560. Checked the new definitions, displays, transitions to the verification section and bibliography on pp. 55–59 at long side 1100. Across all ten manuscripts the checks found 114 numbered A4 pages, 283 outgoing destinations counted by article, no lost links, 132 pinned paths and 122 line ranges. No broken references, unresolved citations or build warnings.

The only new archive member content is four/four.tex. In clean public clones of 82592bb and a2e58e6, Python 3.12.5 rebuilt the archive and Tectonic 0.17.0 rebuilt the changed PDF with `papers/build.sh four/four`. No Git differences. The same build from the extracted archive matched the PDF byte for byte. The other nine sources and PDFs retain the previous clean build.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `d3b4ddd2cd919774de10118ea019dd0e4f156ec5b4c9d2d771c3734790d14caf` |
| [PDF](../four/four.pdf) | `18f0f2862ae21cd3e53946c0540cb12dbc5867e16221ad6d7ac572ed7b3cdd05` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `a1915797744a2ca63725b33ca162ef0636405f1472cafdbaa5196949e45e5f74` |


## Tests on the entire symbolic tree, 14 December 2026

The [manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1a2c369f2541d5bb1144b7a38ce370abd615bd0e) adds §26 and cites the text of Comon et al. for the definition of tree automata. Compared with [the preceding edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/d2f5481b9c12c2fed38156b86411b988d167a4e9), pp. 1–2 update the abstract and finish Definition 1.1 on the first page. On pp. 3–54 only citation numbers changed. Checked the extracted text differences on pp. 3, 11, 21, 24, 42 and 43 against the bibliography. The end of §25 now states explicitly that the lengths are distinct, a tag step adds one argument and right iteration uses the context version of the period theorem. Section 27 starts on p. 60. No previous source, claim, qualification, credit, disclosure or verification link was removed.

Rendered and inspected all 62 pages. Checked pp. 55–62 at long side 1120 pixels, including the displays, the proof with a uniform probe, the verification section and the references. Inspected the edited pages again after clarifications in §§26–27 and the abstract. The ten PDFs have 117 numbered A4 pages and 284 outgoing destinations counted by manuscript, with no lost destinations. Verified all 132 pinned paths and 122 line ranges. No build warnings, unresolved references or missing characters.

At 4a31e87 a clean public clone with Python 3.12.5 and Tectonic 0.17.0 ran `python3 -B papers/package.py` and `papers/build.sh` with no Git difference. Independently ran the same full build from the extracted sources. All ten PDF files matched byte for byte. At c62b33e and 1a2c369 only the switch article changed. Repeated its clean clone and extracted archive builds with matching bytes. Relative to the previous edition the only archive members with changed contents are four/four.tex and papers/references.bib. [Mathematical review](four.md).

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `8e8092d4c9e0f1171efb910438c90768bd09aad962eace872f6d35fef813f33b` |
| [Bibliography](../papers/references.bib) | `b501887db738adbf5f80bc76553e2b47b4367ac4c3dfba8601f9f832fcc9e7a6` |
| [PDF](../four/four.pdf) | `5196e6ca41f8d8a7ea8ffd07adb240476bf50c917976d713b77b7e1810ec388f` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `0a044d493c7ae279bc9abb0d9fcfd0ce75ab070343ba80e654b7b00f696d4b29` |

## 14 December 2026 · hidden inputs and commands

Compared [the preceding edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/7b36adfc73c46608d84607b599a2cedc1a02a424) to [the combined manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3d6ccbc51da11c9d795551cccd87e8df7dc62a59) for issues 79 and 80. Reworded the abstract and added §§27–28 and a verification paragraph. The former verification section is now §29 on p. 65. Source comparison preserves the earlier arguments and all earlier destinations. A first build had a 31.17 pt overfull line in the verification paragraph. Rephrasing removed it. Rendered all 68 pages with Poppler. Checked the title, paragraphs, proof ends, displays, page breaks and references. Pages 2–59 are pixel-identical at the comparison scale. The other nine manuscripts and all supporting inputs are unchanged since their clean builds. Across the ten PDFs the checks covered 123 numbered A4 pages, 285 destinations counted per article, 132 distinct pinned files and 123 line bounds. No lost source URL or unresolved marker.

From clean GitHub clones at the combined revision and [the final clarification](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/89c1db19368beba33307d9690f4169df11bdc087), regenerated the archive with Python 3.12.5 and rebuilt with Tectonic 0.17.0 using `papers/build.sh four/four`. Also rebuilt from a fresh extraction of the source package. Both PDFs matched the committed bytes, without layout or reference warnings. Only four/four.tex changed inside the archive. The hashes below are for the last clarification. Rendered the nine affected pages again. See [the independent readings](four.md).

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `dc76e814bf197e408d45f65f096a6e7035c78877c106fb275482f3d9f80e6627` |
| [PDF](../four/four.pdf) | `27821a3133b4ad150a33280a14d3085a91ba17d390bb394fd5e1f517765b1757` |
| [Source archive](../papers/tlca-10-sources.zip) | `8a12bb727a29c3a6999134ab876c517fad9653ebf2a85c2a0b25704e067defc5` |

## 14 December 2026 · sparse prefixes

[Revised §28.1 and verification](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/f277db46baac6845eb9af1d5d04df6edaf5d52a5) compared to [the first joint paper](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/8cddf8347709c5be716e2ade13108c9b038e54c3). Strengthened Lemma 28.1, keeping the application of its original special case explicit. The former proof by removing the last exception remains in [C080](../research/claims/C080.md). Added examples for the two essential hypotheses and pinned links to the ordinary declarations. The frame theorem, command classification, prior credit, authors, disclosure, references and numbering are unchanged.

Clean public clone and fresh extraction of the standalone archive both reproduced four/four.pdf again after the [reader clarifications](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/bfa104503719b9d868474b2056c7a68010ca5815) with `papers/build.sh four/four` and Tectonic 0.17.0. The archive regenerated byte for byte with Python 3.12.5. Only four/four.tex changed in it. No typesetting or reference warnings. Inspected the 68 rendered pages. Pages 1–61 match the previous edition pixel for pixel at the comparison scale. All 123 numbered A4 pages passed the text, attribution and page checks. Retained all source destinations, 294 destinations counted per PDF in total, 138 distinct pinned files and 131 line bounds checked. Nine unchanged papers retain their earlier clean builds.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `bba7f175c9da6eeab74cb02ed5fc139a03cdfb58438cc7ff42e7c2e27ff2decf` |
| [PDF](../four/four.pdf) | `35ef1e9a829617a86dc7674617f6304e45294ce27dccce0be47c8465a81f8f54` |
| [Source archive](../papers/tlca-10-sources.zip) | `51a8801a487ce6c92d876021283baedb214f0391a49fd632caed69fd5487f14f` |

## Reading a marked input, 14 December 2026

[Issue 82](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/82) adds §29 to [the previous article](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3355f53fa5447fca7368a386e3c4e76944b3ee4a). The verification section is now §30 on p. 71. Added the formal coverage boundary and the finite control command. A long typewriter path initially overflowed by 102.26 pt. Allowing the path to break and putting the remaining question in its own paragraph removed the warning. [Clean revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/969b0cf6ec44704cd7113455af32655352d3eb04) rebuilt with `papers/build.sh four/four` under Tectonic 0.17.0 in a fresh Git checkout and a fresh extraction of the standalone ZIP. Both copies matched the published tree. Python 3.12.5 regenerated the same archive. Its only changed member was four/four.tex.

Inspected the 73 rendered pages. Pages 1–64 match the previous article pixel for pixel at the comparison scale. The end of §28 still precedes the new section. No earlier theorem or evidence link was removed. All ten PDFs passed the page, reference and attribution checks, with 128 A4 pages, 294 destinations counted per article, 138 pinned files and 131 line bounds. The other nine articles retain their clean builds.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `0d0e083a348ac10104582ae1180d914271489ff80c5f9af169e65316b5ee588e` |
| [PDF](../four/four.pdf) | `e295632e133dd7cc481ae6a0f74da29d17579620a6f4f474cbb5692c204d7168` |
| [Source archive](../papers/tlca-10-sources.zip) | `4983aebc541e42035f179b82c9a8af92f4c9a5819f6166f6249c009755140250` |

## Permanent input positions, 14 December 2026

[Issue 83](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/83) adds §30. Against [the previous release](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9ae7d44f7188ed229e87da63dec7f342540bd5c1) the LaTeX change is additive. The first 70 pages match at the comparison scale. Inspected pages 71–79 after strengthening the conclusion, then pages 73–79 again after clarifying the bound. The final verification section starts on p. 77. All ten PDF checks passed, 134 A4 pages, 294 destinations counted per article, 138 pinned paths, 131 line checks. The change preserves all old links. The nine unaffected manuscripts retain their clean builds.

At [the checked source](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/6c8993241c84dd7391fe327f657d9f6165195250) a clean Git clone and extracted package both reproduced the identical PDF with Tectonic 0.17.0 and `papers/build.sh four/four`. No significant warning. Python 3.12.5 rebuilt the same archive. Only the four/four.tex member changed.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `bb3a25e9e44a6b715875e8acaa6e3d2ff5c4852c57aa96dd56852cd8ba4f3fcf` |
| [PDF](../four/four.pdf) | `b6ed1a55ae35922e8b010cfc3dc049a8b2f80471319897fffd09df231ab0a7a0` |
| [Archive](../papers/tlca-10-sources.zip) | `2c55eff71f3fd8ceb96bc3f4d5b7fd38b81801a05464bf85a2b836c74faa4b37` |

## Linking the indexed cut, 14 December 2026

[Issue 84](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/84) revises §31 and two notation points in §30 of [the previous paper](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1a0484d499afe99b71597651a86b4c60b7432910). The verification section starts on p. 76 and links the cut and propagation proofs on p. 79. The first 72 pages match pixel for pixel at the comparison scale. Reinspected pp. 73–79. All ten articles passed, 134 A4 pages, 305 destinations counted per article, 145 pinned paths and 141 line checks. No old link or mathematical clause was removed. All unchanged articles retain the earlier clean builds.

At [the verified source](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/c48ca92772049f1f18d66f36f6a74f45175f4d34) both a public clone and extracted package produced identical results with Tectonic 0.17.0 and `papers/build.sh four/four`. No significant warning. Python 3.12.5 regenerated the same ZIP. Only four/four.tex changed inside.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `5af968d63f1e231122f02ff17cefd0bd0ba71401a7cb370043dae364274dd7a7` |
| [PDF](../four/four.pdf) | `9aa1a1e67f8a5eecc56ea6cdb7d1e43c0bdaa2d0adf8506bc3b5d92865024d65` |
| [Archive](../papers/tlca-10-sources.zip) | `03abcaf88965c8bca764d77a8c31a195da1c4401bbb19abc7afabe30f3477b8f` |

## Two lists for one input, 14 December 2026

[Issue 85](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/85) adds §31 to [the earlier article](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/afd27fef894d82a4c5edc716e765ad1652f394c9). No earlier statement or proof was removed. The first 75 pages agree pixel for pixel at the comparison scale. Inspected the eight remaining rendered pages and the typeset equations, proofs and transition to §32 on p. 80. All ten articles passed with 138 A4 pages, 306 destinations counted per article, 146 pinned paths and 142 line checks. No old link lost. After review I compared all 83 pages with 2cb133f, rechecked links and inspected all six reflowed pages, 78–83. A further wording change affected only pp. 78–79, both inspected again. The nine unchanged articles retain their clean builds.

At [the paper revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/23f94c7547760276fd02abcd645414baf56998c4) a clean Git checkout and a fresh extraction of the standalone package both reproduced the same PDF under Tectonic 0.17.0 with `papers/build.sh four/four`. No significant warning. Python 3.12.5 reproduced the archive, whose only changed member is four/four.tex.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `a8da582e477c97d7138218c5779830bfdd52c9581d747db7bd19c874596b4544` |
| [PDF](../four/four.pdf) | `4be633928b12b009b09f3371ca63565a7323279c2908db181ea880ad4e79bcf4` |
| [Archive](../papers/tlca-10-sources.zip) | `58a005c97be8808d0018e4bfa25a326d1c37de6de615282b0eaf3d49ece5733d` |

## The formal paired application, 14 December 2026

[The verification paragraph](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/c7a34fc3d269f8730752cf04c123c283a3df47b9) adds ten direct links, including the hypothesis, extraction and controls. Only pp. 82–83 changed in the 83-page paper. Compared every page and visually inspected both changed pages. No earlier proof or link was removed. Across ten papers, 138 A4 pages passed the text, metadata and link checks with 316 destinations, 154 pinned paths and 151 line checks.

A clean public checkout and the standalone extraction both reproduced the PDF with `papers/build.sh four/four` under Tectonic 0.17.0, without significant warnings. Python 3.12.5 regenerated the ZIP. Only four/four.tex changed inside the archive.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `dab24efcae63f15848b4bb8f40748b5419c78f5491215940f11ee5300dfae178` |
| [PDF](../four/four.pdf) | `70c1f71b9679b737c6e975cf18a47e8aa212e493e63e015b475ac7664ec3e895` |
| [Archive](../papers/tlca-10-sources.zip) | `5d61f32d0c9ff15f84b657c6f162f401b493d5767dc8eeb1e5d83548ce720350` |

## A single command, 14 December 2026

[Issue 87](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/87) adds a new §32 and moves verification to §33. Relative to [the prior edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b42f18dfbc8645133183f9500f37a86481e595ab) the first 79 pages of the paired article match at the comparison scale. Reviewed the twelve remaining pages including the shift inequality, argument order, repeated changes and one-letter corollary. The final two clarifications affected pp. 85–91, all inspected again. Updated pointers to pp. 88 and 90. No previous theorem, proof or link removed. The nine other articles retain their clean builds. All ten papers, 146 A4 pages, 316 destinations, 154 pinned paths and 151 line checks passed.

The [revised manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/d60576bbe1ab9202c6aa9ec843aa62b833a681e9) reproduced byte for byte in a clean Git clone and a separate source extraction using Tectonic 0.17.0 and `papers/build.sh four/four`. No significant warning. Python 3.12.5 rebuilt the package. Only four/four.tex changed inside the ZIP.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `ef2756daed0e95ffae7471466eb1ce6bfd968cde8546bc5a2b2453a5a5a93cf9` |
| [PDF](../four/four.pdf) | `8e71214e294f7e20849818df7330f6fd3d12a89551f9aee6f6110e4b0fae9fe2` |
| [Archive](../papers/tlca-10-sources.zip) | `053975b2dd1ec4501e2bc96b50bcdb3f8476b48184f76b041b61a1eaf13b25e2` |

## Comparing the displayed calls, 14 December 2026

[Issue 88](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/88) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/27fa9aa982a27df8ff1c384742716f304265221c). In the 91-page article only p. 91 changed at the comparison scale. Read back the new paragraph against the statements and inspected the rendered page. It names the precise hypotheses and keeps the application on paper. The other nine papers retain their verified builds. Ten papers, 146 A4 pages, 323 destinations, 160 pinned paths and 157 line checks passed.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `59b4594a208412940f61736f89d589c13c583aa9cdc8dc0ae6d1cb2d96f5f726` |
| [PDF](../four/four.pdf) | `dd8515ae2cf2eaf2bb9e7d7226d4617b9ffb223a76022bdf369b546d5186b17b` |
| [Archive](../papers/tlca-10-sources.zip) | `c81c90026f3c9d51b27790e12e4dbc2c7b53fb7bcdb4173872a535a3ad30491b` |

## Two returning alternatives, 14 December 2026

[Issue 89](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/89) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/0972aeba29bcf7dd00b926c3d38d1398fe4abd08). The 100-page article adds §33 and moves verification to §34. Read back the theorem and examples, the residual induction, the terminal cases and the uniform descent after review. Pages 2–87 matched the previous edition at the comparison resolution. Inspected p. 1 and pp. 88–100 including all new notation and page transitions. Checked links to pp. 97, 99 and 100. All ten manuscripts, 155 A4 pages, 323 destinations, 160 pinned paths and 157 line checks passed.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `4a4295691953c53ab5dbab8b24c6d4d2458fd0ee0fb35333b330a5cb2afeedd2` |
| [PDF](../four/four.pdf) | `c86022b1577a13e69d4c341a0340e93642baf02c3f769519e9b89cca1354e60f` |
| [Archive](../papers/tlca-10-sources.zip) | `5798cd35497b1a949cd1b031cbb5e4acbf023a74d75d0d4f911e8a20e978fae9` |

## Directed comparisons, 14 December 2026

[Issue 90](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/90) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/0dcd77df8cd6296a84ca8e977a3899a0fc8594ad). Updated the formal mapping on p. 100 and preserved the earlier proofs. Pages 1–99 were pixel identical at comparison resolution. Inspected pp. 100–101 including the references. All ten manuscripts, 156 A4 pages, 331 destinations, 166 pinned paths and 164 line checks passed.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `ee42fb8573672a21e56d527f6b931f6dcccbcffcafbc104ba4e93bae70addaa7` |
| [PDF](../four/four.pdf) | `43a98ecf1e85bf36b136fba9a80e3aa1cf2cbb7801228aa3c2bc4c89c8e6eb3e` |
| [Archive](../papers/tlca-10-sources.zip) | `d25d867771c7d09c02a289b83d8bd2b3307df9336e6c85a42aaf1395a8d196f1` |

## Short erasures with later responses, 14 December 2026

[Issue 91](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/91) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1738ddc9b48bee2ad9d462532d4e776848622960). Added §34, including the mixed frame proof, the lower exit argument and the specified delay in Corollary 34.2. Pages 1–96 matched the preceding edition at comparison resolution. Inspected pp. 97–104 and updated verification links to pp. 100, 103 and 104. All ten manuscripts, 159 A4 pages, 331 destinations, 166 pinned paths and 164 line checks passed.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `d8fa55405f204ff4bc1495c4de7388e37aafb1eafe6a8ed05acbe2cf37137b1d` |
| [PDF](../four/four.pdf) | `39a919af7c46d6916a5f0881d20d9cc80a12e73ab513cdef53906db9213083d9` |
| [Archive](../papers/tlca-10-sources.zip) | `06c62507e8d44ee3c2c387b49d7f587cc85ad6335c963762f917f6ac2790d3f8` |

## Exact projections and the marked chain, 14 December 2026

[Issue 92](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/92) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/36d83b0c9e17dcc286175953ffda73e2fdb8b72a). Added §35 and the formal mapping for issue 93. Pages 1–99 matched the previous rendering at comparison resolution. Inspected pp. 100–108, including the chain displays, transitions and bibliography. Updated page references to the verification section. Checks across all ten papers covered 163 A4 pages, 339 destinations, 172 pinned paths and 171 line references.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `2647619eb3caedf6e0c8ba163aa2fc2060ea57b0da7b2e937fc1dfc991a144b3` |
| [PDF](../four/four.pdf) | `2f2bbf166e03b6b152f0a26d53c5608c2770a2f5c9d722e681a1010b6fba8092` |
| [Archive](../papers/tlca-10-sources.zip) | `f4954c4441275fca59e891ea47baa519285256dbe03570f982b67b7779ab077b` |

## Finite trees of later responses, 14 December 2026

[Issue 96](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/96) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1a1cf64a4744004ed8e790d0ba7dfd6f36cde81f). Added §36 with the one-stage and iterated arguments of issues 94 and 96, and the verification map for issue 95. Pages 1–103 match the previous rendering at comparison resolution. Inspected pp. 104–114 including the derivations, proof breaks, bibliography and statement of the remaining degree question. All ten manuscripts passed the checks on 169 A4 pages with 345 destinations, 177 pinned paths and 176 line references.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `29aeea63bc659ecb555b5c47701874194a9d5b367da8b9778ab6a4006ff577d0` |
| [PDF](../four/four.pdf) | `18fea92c78c63306fe4e89ccffbb0c256d777c523c1ecb9230c1360c35e0e483` |
| [Archive](../papers/tlca-10-sources.zip) | `5bb19462435dbdfa2c1ccd5d25d0c0968857b06811a1181215a60c480a5215b3` |

## Repeated calls and the revised exit argument, 14 December 2026

[Issue 97](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/97) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/bd17e7394eda86f04229b12b106117e33986b336). Combined publication revision for issues 94–97. Added the clarification after review in §36 and the repeated calls in §37. The earlier 114-page draft above was an intermediate build. Pages 1–104 matched that draft at comparison resolution. Inspected pp. 105–118, including the added remark, the marked-call displays, the degree proof and bibliography. The ten manuscripts total 173 A4 pages with 347 destinations. Checks confirmed 179 pinned paths and 176 line references.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `c4a7637a5afbbe482717d8ec3b65a5d5f6a12bbb27234430701c7660a811a8be` |
| [PDF](../four/four.pdf) | `7f0920fe08a66e62406a531e2b06a1e3bdbe2c624b3de24414e6725e5130ef78` |
| [Archive](../papers/tlca-10-sources.zip) | `f1a41a0be2c088f851a01d8df2f03bf657db3e4f25bdb0a3fbbe6b4143185d37` |

## Review of the response tree arguments, 14 December 2026

[Issue 97](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/97) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/7a6037744417f1778d59391fcfd9032609d3ab14). The revised proof distinguishes strict and immediate trees, a fixed exit from literal recovery, and an existing full frame from the first introduction of a singleton. Render comparison for pages 1–104 matched the preceding proof draft. Pages 105–118 were read in that revision. In the final edit pages 1–110 matched it pixel for pixel, and pages 111–119 were rendered and inspected again. Across ten papers the checks found 174 A4 pages, 347 link destinations, 179 pinned paths and 176 line references. These hashes replace the two drafts above.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `984128b528876624aebc0e36e441b69b7d8f5b9dfc672fcc7e29ee92b8bef45c` |
| [PDF](../four/four.pdf) | `f4f2f9b64276af33d5f810c3b61e113b45f9ce7e20a66941c1e79eaf88036b8c` |
| [Archive](../papers/tlca-10-sources.zip) | `962018d2a1bf5daf68b96382cff871345424fd43ea0e1ef5dc9b8c2ab4d68e72` |

## Earlier inputs and cyclic response equations, 14 December 2026

[Issue 98](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/98) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/ff27bc5e92180052da8591ac86e00db30363103c). The [first typeset proof](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/43f3e2a7b74824090ad8eb2b6b667f224c573daf) preserved the previous pages 1–113 pixel for pixel. Pages 114–124 were rendered and inspected. The [combined revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/8109b0a07c504b17a151a1e5d6ef4dfd2c49e6b0) preserves pages 1–116 of that proof. Inspected the new pages 117–128. The review revision preserves pages 1–118 of the combined version. Inspected pages 119–128 again, including the cyclic example, display alignment, section transitions and the verification appendix. The ten papers now have 183 A4 pages in total. The checks cover 352 destinations, 182 pinned paths and 179 line references. Corrected older page and audit ranges in the guides. The [review](four.md) distinguishes the Lean result about old steps from the ordinary mathematical arguments.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `59fb87aae1d4744cc9db0318f02618e40a29254031b25fd10a19e17bfd8da864` |
| [PDF](../four/four.pdf) | `32688e743b98cb04140306b10090e9a13541c862ce5456a76e8df9fa48a44a4e` |
| [Archive](../papers/tlca-10-sources.zip) | `f773deac8c43fa379323a41db48b337c85fb59722af95f1fbae8b2f277ef560d` |

## Changing inputs and fixed delays, 14 December 2026

[Issue 101](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/101) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/864643156d69438afc53d25120f2c194ad7493af). The [preceding manuscript](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/c17cc20ee57766568a1fbd8714ee240e4c2345bc/four/four.pdf) and the new version have identical rendered pages 1–123. Inspected pages 124–132 of the first typeset extension, then 124–133 again after adding the fixed schedule theorem. Checked that the order of cross-references matches the cases in Corollary 40.5. The ten manuscripts have 188 A4 pages. All previous links remain. The audit counted 352 destinations, 182 pinned paths and 179 line checks. The [review](four.md) separates these results from the earlier Lean lemmas.

Clean Git and independent ZIP builds with Tectonic 0.17.0 and `papers/build.sh four/four` reproduced the public candidate PDF byte for byte without significant warnings. Python 3.12.5 regenerated the archive. Only four/four.tex changed within it.

| File | SHA-256 |
| --- | --- |
| [LaTeX](../four/four.tex) | `2e00f12e8c4c947873d1cd202d7464ee2f025ed84704b1acbe9396f7ae0c1e2b` |
| [PDF](../four/four.pdf) | `7eadc27b6e466be15e8194dafc764a9b6bcd04745e56841c585cfa740025f741` |
| [Archive](../papers/tlca-10-sources.zip) | `19b7c3e20cff4e693d0d1aea775743378c1e4fe47bef94826f3a9c620ddbebc6` |

## Complete switch proof, 15 December 2026

[Issue 112](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/112) · [Final article sources](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/f542233fe36944e529c4a91291cd17eea4ea9a79) · [Preceding edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b45df4668e49db6d8fc56fd6acc26ad15b7e1cae) · [Mathematical review and three kernel replays](gates109.md#clean-replay-for-the-full-article-15-december-2026)

[Theorem 42.1](../four/four.pdf#page=132) now has its full proof in the source package, including [the literal example](../four/four.pdf#page=136) and [the formal boundary](../four/four.pdf#page=141). The earlier sentence in §4 that called the lower bound missing is corrected. The proof still concerns a varying closed ordinary input with two fixed alternative rules. It does not answer the pointwise comparison. The new proof text retains the notes and their review as a historical record. The [general paper](../degree/degree.pdf#page=5) links to the precise restricted result. Edits in the [general appendix](../degree/details.pdf#page=7) keep the last reference with the others and preserve the size argument and attribution. The other seven papers are byte-identical to the previous edition.

### Checks

* **PASS** from a clean public clone of `26a69281cb7e389f2d31c9380ba471a53d023793`. Python 3.12.5 regenerated the [archive](../papers/tlca-10-sources.zip) byte for byte. All 17 entries matched their Git sources, including the build script, shared style and BibTeX database. With Tectonic 0.17.0, `papers/build.sh` produced ten matching PDFs without significant warnings. Running the same command in a separate fresh extraction under `tlca-10` yielded the same ten byte sequences. No Lean or network source files are required to read the proofs. A first build may download TeX packages.
* **PASS** after the [reader’s clarifications](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/f542233fe36944e529c4a91291cd17eea4ea9a79). Repeated the clean Git and archive builds for the revised article. The other nine LaTeX files and PDFs, the style and bibliography were unchanged. Rechecked all 17 archive entries and all links, rendered the full article and inspected the four changed pages again.
* **PASS** for `python3.12 -B scripts/reproduce.py --formal` on clean `26a6928`. All 49 tests and 16 registered experiments passed. `python3.12 -B packing/check.py` passed its eight checks. The reproduction script checks one Lean 4.33.1 infrastructure example. The [three mathematical audits](gates109.md#clean-replay-for-the-full-article-15-december-2026) use Lean 4.36.0 and Nanoda.
* **PASS** for visual inspection of every rendered page, including the changed pages after revision. The final set has 196 numbered A4 pages. Checked the alignment, page transitions, title, attribution, disclosures, references, fonts and all new mathematical displays. At 1,220 pixels per page height, all pages before §42 of the switch paper except pp. 1, 3, 4, 11, 21, 24, 42, 43, 59, 63, 79 and 128 matched the previous rendering. Those differences reflect the introduction, date, correction in §4 and citation numbers. All 41 earlier sections are retained.
* **PASS** for link preservation. The ten articles retain all 364 previous URI destinations and have 376 destinations, counting each destination once per article. Checked 200 distinct revision and path pairs in Git and 192 line references against the pinned sources. All 44 linked revisions are ancestors of this release. The 16 distinct external pages outside those paths returned HTTP 200 after redirects. The PDF inspection also checked 1,020 internal link occurrences and the named destinations. The Cornell notes on two stacks are dated 4 November 2020 on p. 1 of the PDF hosted under the 2025 course URL. The machine proof here includes the input and output conventions specific to this reduction.

### Source and output hashes

| Reading copy | LaTeX SHA-256 | PDF SHA-256 |
| --- | --- | --- |
| [choice/binary.pdf](../choice/binary.pdf) | `f9979783a5012bdd122af97562cb894f81054b49605d872f06e5e73fbfb8be5d` | `460c7fb1a7995f49bc4eadb35b7a9cd56a8c0ac6ca537737705a0e706fa75dff` |
| [choice/choice.pdf](../choice/choice.pdf) | `6d7a0dd04a73617f31998e03d878fc84f523de6a9b112d647f4e201a91cf203a` | `346ad9b07a62c453a1e25cfa68e8311ff97bf936bf935224e370a0877fcd5538` |
| [classification/classification.pdf](../classification/classification.pdf) | `783bdc84de4d960a1d8ffe0be78b45070f860ecd379f07ad42a0423962454deb` | `0190ced8df7f58e34eee398726406b08e4cb4fceb6a9a7a6a0c260572c8f64e2` |
| [degree/degree.pdf](../degree/degree.pdf) | `72ab7a1342c60b8161da58a692ccad7cf9cbd4e09107087832dbb60384916fb6` | `e2c7af21302b80c1e96ba2956b675aac21f54b4e65b3f2f1087e8996e4eb4ac1` |
| [degree/details.pdf](../degree/details.pdf) | `51834df9f7ff57ffeb499f51f1350070f2d176de6efdd268372ac8e807217916` | `ca2e89546dc65e0294af946cd7cf01a1e361f88fdb16b538e26ca8e4018d9e09` |
| [extensions/factors.pdf](../extensions/factors.pdf) | `5276acf4bbb4400fc967b09f4b585441f76548ccc4ba6964369574d3a52744e3` | `f3f5dce1e1cbefee8e4c78c5c9db5018ce415ee99b875452ae1c4c45b77d3cfa` |
| [four/four.pdf](../four/four.pdf) | `18a078267fbc102b16f4b6eed9510822587070d86ed63290f8281824094c0336` | `7d3175ff15d08fd79a3f7d9f1d998b0270ad4608dd7ad3a8f9e61beae2955493` |
| [lambda/branch.pdf](../lambda/branch.pdf) | `93eabc75299722252d3abdd6fc39b075d6d4e346e1552d51c03d56f9be2c5f5a` | `f90e755242930152b52874dacb4281d2118d09c23b5d33c6e3565e849f2f3717` |
| [negative/ranks.pdf](../negative/ranks.pdf) | `b0f7c17272076bca28b4aaaa962a0104713bfd30dbf237e2a59f4700bbc4d837` | `00e9b7ab5f6d18d0f9ec110fb1db36e564231c76a95fb1b2fc2c07b14768c581` |
| [packing/packing.pdf](../packing/packing.pdf) | `2e42da481bfd2c0cc35f412e35b9cae2fc64d9d6dfd036decb65780b44fc0ce1` | `b41f4de693553e769cd1168959da928a498b004abf69ab930b90de63295d1989` |

[Standalone sources](../papers/tlca-10-sources.zip) SHA-256 `53806ca7419ee67d10dce2598ee5c99bc585315227a9dc73f6c2555092691c93`.

## Least pattern size, 15 December 2026

[Issue 113](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/113) · [Article revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/bbbefd98e30c40c853a3423fdf45dd96c69a7dc0) · [Previous complete set](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9d03c07cd3c065c062e476be106f885dea236d86) · [Formal review and proof exports](pattern113.md)

[Theorem 43.1](../four/four.pdf#page=142) and [its editable source](../four/four.tex) cover the information needed to bound a successful pattern. The article gives the infinite-fibre characterization, an example showing why one irrelevant reading does not suffice, and a separate oracle proof. The abstract now leads with the degree and size statements. Sections 1–41 are unchanged. The last subsection of §42 distinguishes the earlier 29-root audit from the current one.

**PASS** on a fresh public clone of `bbbefd98e30c40c853a3423fdf45dd96c69a7dc0`. Regenerating the archive with Python 3.12.5 matched every byte. All 17 members agree with Git. Ran `papers/build.sh four/four` from clean Git and again in an independent archive extraction using Tectonic 0.17.0. Both PDFs match the committed copy without significant warnings. The remaining nine sources, PDFs, style and bibliography have the same hashes as in [the preceding check](#complete-switch-proof-15-december-2026).

**PASS** for the rendered pages and links. Rendered the revised article at 1,220 pixels per page. Pages 2–141 have identical pixels to the previous edition. Inspected the new first page and pp. 142–147. Across all ten articles there are 201 numbered A4 pages. All 376 previous URI destinations remain, with 387 now, counting distinct addresses per article. Checked 209 revision and file pairs, 201 line references, 46 pinned revisions in the Git history and 1,057 internal PDF links. All 16 distinct external URLs outside pinned files returned HTTP 200 after redirects.

| File | SHA-256 |
| --- | --- |
| [four/four.tex](../four/four.tex) | `26c9c6e903dd4711dd33a19d59349908054873799a1a5b2718eb857fa29d9cd7` |
| [four/four.pdf](../four/four.pdf) | `1838876ea87a432326c6e2668254e542dc11f426522261c76923ee0724119a6d` |
| [Standalone sources](../papers/tlca-10-sources.zip) | `64fc109125a0f807c2e0510a35a9c6f61b60d80c25ccc7a91b941711c4436755` |

## A fixed reader, 15 December 2026

[Issue 114](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/114) · [Article revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/33a4e90c8df9acc4e8767dfb8cb4a0fc400c4701) · [Previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/93fa2f6f424d6e1d2d5ff16a6903087bf84f437e) · [Formal checks](column114.md)

[Section 44](../four/four.pdf#page=146) gives the fixed reader for the degree theorem. [Proposition 44.1](../four/four.tex) proves both divisions and the entry points for both projections. Example 44.2 distinguishes the column from the final quotient. Section 42.10 points to the new verification. No earlier theorem, premise, link, disclosure or citation was removed.

**PASS** from a fresh public checkout of `33a4e90c8df9acc4e8767dfb8cb4a0fc400c4701`. Python 3.12.5 reproduced [the archive](../papers/tlca-10-sources.zip) exactly, including all 17 entries. Ran `papers/build.sh four/four` independently in clean Git and in the unpacked source package with Tectonic 0.17.0. Both builds matched the committed PDF byte for byte without significant warnings. The other nine articles, bibliography and style have unchanged hashes.

**PASS** for the rendered files. Compared all 148 switch pages at a height of 1,220 pixels with the previous edition and inspected pp. 141–142 and 146–148, the only revised or new pages. The ten articles now have 202 numbered A4 pages, 1,063 internal links and 395 distinct URI destinations counted per article, retaining all 387 earlier ones. Checked 215 revision and path pairs, 206 line references, 48 pinned revisions and equality of the 16 external addresses with those as in [the previous check](#least-pattern-size-15-december-2026).

| File | SHA-256 |
| --- | --- |
| [four/four.tex](../four/four.tex) | `ecebb945e4dd9e2b91564c2c69acd546f58a982aebe7ecaaa8da3df1f76d3131` |
| [four/four.pdf](../four/four.pdf) | `2174dfebc31426a898f50277c77bc117303dd71e38e06d7464c9c42e84383ec8` |
| [papers/tlca-10-sources.zip](../papers/tlca-10-sources.zip) | `d33488db8c99e6084f59fc3963cf025e7e719f358c9d126e57453aeb8cd05ca1` |

## Direct arithmetic compiler, 15 December 2026

[Issue 115](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/115) · [First article revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/e315673a301a69bcd12270bb8d8ab91d8bc0bb38) · [Previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b1ab8b2141a36440a43f5cffb8dd362586112c75) · [Formal checks](matrix115.md)

[Section 45](../four/four.pdf#page=147) gives the direct compiler. Theorem 45.1 on p. 148 replaces the supplied value machine by a finite expression. Section 45.3 distinguishes this reduction from the use of Kleene’s theorem. Sections 42 and 44 retain the original machine formulations and the earlier audits. Added [Dean on recursive functions](../sources/README.md#a-direct-evaluator-for-the-arithmetic-predicate-15-december-2026) to the references. The earlier results, citations, disclosures and revision links remain.

**PASS** from a clean public checkout of `e315673a301a69bcd12270bb8d8ab91d8bc0bb38`. Python 3.12.5 reproduced all 17 ZIP entries and the archive itself. Built all ten articles twice with `papers/build.sh` and Tectonic 0.17.0, from the checkout and from an independent extraction. Both sets of PDFs matched the published files byte for byte. After the paper review, the [clarified text](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/211dfbdab1b5543db1cdc7f05e2249a05aab7e43) changed only the switch article and archive. Both clean builds of `four/four` and the ZIP check passed again at `211dfbdab1b5543db1cdc7f05e2249a05aab7e43`. The other nine PDFs and sources have identical hashes to the full build. No significant warnings.

**PASS** on the rendered pages. Compared all 151 switch pages with the previous rendering at a height of 1,220 pixels. Inspected pp. 147–151 and every changed line on pp. 1, 3, 11, 21, 24, 42, 43, 59, 63, 79, 128, 133, 141, 142 and 145. The other nine PDFs are unchanged. Across the ten articles there are 205 numbered A4 pages, 1,086 internal links and 405 distinct URI destinations counted per article. All 395 earlier destinations remain. Checked 224 revision and path pairs, 212 line references and 50 pinned revisions. All 17 external addresses returned HTTP 200 after redirects.

| File | SHA-256 |
| --- | --- |
| [four/four.tex](../four/four.tex) | `60f7afd6c7cdfe369bad849f96e891c537b8eeb8fb5670a278625e7e063e1dce` |
| [four/four.pdf](../four/four.pdf) | `157d6493cafbbe3e6086068166cc0bdbe8dec0f625f99fd872d30b2600a2916b` |
| [papers/references.bib](../papers/references.bib) | `e5d971d2a4dfff3acd63a18b4865f8a18aedc87897f7d2ae69e2c1f0a70f728e` |
| [papers/tlca-10-sources.zip](../papers/tlca-10-sources.zip) | `484d5e0d4566efe73fd8669a8a59cecde745b9dd4dcce792b7f6e89c28112b6a` |

## Normal input family, 15 December 2026

[Issue 116](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/116) · [First article revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/4f4edba34c112503dbbbfff55368ec146076bc4f) · [Previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/431670bc60a7146e819d7db9341abf8c229d2cb1) · [Proof and scope](normal116.md)

[Theorem 46.1](../four/four.pdf#page=150) and [Corollary 46.5](../four/four.pdf#page=153) concern the two switch degrees and pattern size on the same normal family. The abstract states the restriction. The [reference list](../papers/references.bib) adds Tromp’s prior account of the chain and pair calculation and extends the pointer to Marks to include the injective parameter theorem. No earlier result, reference, disclosure or external destination was removed.

**PASS** on clean public revision `4f4edba34c112503dbbbfff55368ec146076bc4f`. Python 3.12.5 reproduced [all 17 archive entries](../papers/tlca-10-sources.zip) and the ZIP exactly. With Tectonic 0.17.0 ran `papers/build.sh` twice, once from clean Git and once from an independent extraction. All ten PDFs agreed with Git and with each other byte for byte. Only the switch text and the shared references changed. The other three PDF changes are confined to their bibliographies. A line overran the column in the first draft of the specialization proof. Displaying the quantifiers resolved it. Neither clean build produced significant warnings.

**PASS** at the [revised proof](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/90245bd3bbf3dfba7911ddf62e802efd9a52b24d). After a paper reader’s objection we expanded [Lemma 46.4](../four/four.pdf#page=151) to cover the prefixes of a factored path and the protected address in the last bracket. Verified all 17 entries again and rebuilt the revised article byte for byte in both clean environments. Compared all unchanged files against the earlier clean build.

**PASS** for rendering and links. Rendered at a height of 1,220 pixels. Compared to earlier inspected renders. Checked all changed pages including pp. 1 and 150–155 of the switch paper, p. 6 of the short degree paper, p. 7 of its companion and p. 6 of the four-symbol paper. Across ten articles there are 209 numbered A4 pages, 1,119 internal links and 417 distinct URI destinations counted per article, retaining all 405 earlier ones. Verified 234 revision and path pairs, 220 line targets and 52 pinned revisions. All 18 external addresses returned HTTP 200 after redirects.

| File | SHA-256 |
| --- | --- |
| [four/four.tex](../four/four.tex) | `802f8ac5bb5a1fc1d61fea1138bf859096aceab2179089c33cd022cdbaf3d226` |
| [four/four.pdf](../four/four.pdf) | `e1494be172b184478b3eb3174fc346755b3782cbafda4f9a0b572fc461452160` |
| [degree/degree.pdf](../degree/degree.pdf) | `d1fbb32f83d3dd248bdac3c7e4e81f9d51b4d35a448e50496b005344e2ad1077` |
| [degree/details.pdf](../degree/details.pdf) | `5b2d98ee6054039947335997f3800a3a0535d2bb35909103a3fcb3786ef8ce16` |
| [packing/packing.pdf](../packing/packing.pdf) | `b1d8c172d3540b9d2fa89562552c131de5ee21d26d51ccf88fdbb5f5b3f48f2a` |
| [papers/references.bib](../papers/references.bib) | `e26f68ec45037a4f678495d24558f2fe8394aca17a1db2f3bf7756fe0d397dd1` |
| [papers/tlca-10-sources.zip](../papers/tlca-10-sources.zip) | `5082a8b0219825bff7db31ef5c5a9fe90503b8cb78076e2016ac6f7ff0a1b30e` |

## Numerical path tests, 15 December 2026

[Issue 117](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/117) · [First article sources](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/d1bbb124aac009f615b55cdf424e033ce9c292e1) · [Previous edition](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/99d88a839eaf3be29bc2a97cc298144c55919ab1) · [Formal scope and reviews](paths117.md)

[Theorem 47.1](../four/four.pdf#page=154) gives the three numerical formulas. [Lemma 47.2](../four/four.pdf#page=155) handles every finite table. [Example 47.3](../four/four.pdf#page=156) follows copied switches with independent choices. Two earlier passages now point to the explicit coding and replay proofs. The other nine articles and the shared style and bibliography are unchanged.

**PASS** from a clean public clone of `d1bbb124aac009f615b55cdf424e033ce9c292e1`. Python 3.12.5 regenerated the [source archive](../papers/tlca-10-sources.zip) byte for byte. All 17 entries matched the source files. Ran `papers/build.sh` using Tectonic 0.17.0 on the clean clone and separately from the extracted ZIP. All ten PDFs matched the committed copies and each other byte for byte. The first typesetting attempt had a slight overrun in the last quantifier formula. Aligning the three equivalences resolved it. Neither clean build produced significant warnings.

**PASS** again after the [reader’s clarifications](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/a4fa8a7fc0b047d5d87d47749f1718afcc085530). Regenerated the ZIP and verified all 17 entries against this revision. Rebuilt the switch paper with `papers/build.sh four/four` from a new public clone and from its separate archive extraction. Both outputs matched the revised public PDF on the branch. The hash comparison confirmed the other nine articles and shared files did not change. Checked pp. 154–157 again.

**PASS** for layout and links. Compared all 157 switch pages at a height of 1,220 pixels against the inspected earlier edition. Reviewed every new or changed page, pp. 132, 150 and 154–157, including the transition from §46 to §47 and the references. The other nine PDFs match their previous reviewed bytes. Across all ten papers the 211 numbered A4 pages have 1,129 internal links and 425 distinct URI destinations counted per article. They preserve all 417 earlier destinations. Checked all 241 revision and path pairs, 227 line targets and 54 pinned revisions in Git. All 18 external addresses returned HTTP 200 after redirects. Titles, authors, disclosures and prior credit are retained.

| Reading copy | LaTeX SHA-256 | PDF SHA-256 |
| --- | --- | --- |
| [choice/binary.pdf](../choice/binary.pdf) | `f9979783a5012bdd122af97562cb894f81054b49605d872f06e5e73fbfb8be5d` | `460c7fb1a7995f49bc4eadb35b7a9cd56a8c0ac6ca537737705a0e706fa75dff` |
| [choice/choice.pdf](../choice/choice.pdf) | `6d7a0dd04a73617f31998e03d878fc84f523de6a9b112d647f4e201a91cf203a` | `346ad9b07a62c453a1e25cfa68e8311ff97bf936bf935224e370a0877fcd5538` |
| [classification/classification.pdf](../classification/classification.pdf) | `783bdc84de4d960a1d8ffe0be78b45070f860ecd379f07ad42a0423962454deb` | `0190ced8df7f58e34eee398726406b08e4cb4fceb6a9a7a6a0c260572c8f64e2` |
| [degree/degree.pdf](../degree/degree.pdf) | `72ab7a1342c60b8161da58a692ccad7cf9cbd4e09107087832dbb60384916fb6` | `d1fbb32f83d3dd248bdac3c7e4e81f9d51b4d35a448e50496b005344e2ad1077` |
| [degree/details.pdf](../degree/details.pdf) | `51834df9f7ff57ffeb499f51f1350070f2d176de6efdd268372ac8e807217916` | `5b2d98ee6054039947335997f3800a3a0535d2bb35909103a3fcb3786ef8ce16` |
| [extensions/factors.pdf](../extensions/factors.pdf) | `5276acf4bbb4400fc967b09f4b585441f76548ccc4ba6964369574d3a52744e3` | `f3f5dce1e1cbefee8e4c78c5c9db5018ce415ee99b875452ae1c4c45b77d3cfa` |
| [four/four.pdf](../four/four.pdf) | `c83a3ae841e40425d243cfa2f615665f8dc4c9e785ea76cc4ae5614e06d4b7a8` | `cabd887ecd76e178b5d29860bc1127260c2d3b96204fe501d5bcf5bf689ae135` |
| [lambda/branch.pdf](../lambda/branch.pdf) | `93eabc75299722252d3abdd6fc39b075d6d4e346e1552d51c03d56f9be2c5f5a` | `f90e755242930152b52874dacb4281d2118d09c23b5d33c6e3565e849f2f3717` |
| [negative/ranks.pdf](../negative/ranks.pdf) | `b0f7c17272076bca28b4aaaa962a0104713bfd30dbf237e2a59f4700bbc4d837` | `00e9b7ab5f6d18d0f9ec110fb1db36e564231c76a95fb1b2fc2c07b14768c581` |
| [packing/packing.pdf](../packing/packing.pdf) | `2e42da481bfd2c0cc35f412e35b9cae2fc64d9d6dfd036decb65780b44fc0ce1` | `b1d8c172d3540b9d2fa89562552c131de5ee21d26d51ccf88fdbb5f5b3f48f2a` |

[Standalone sources](../papers/tlca-10-sources.zip) SHA-256 `63bb526200424edb168c5be0880bef7a092a952e77d9fd37cbb1889fb6a112b1`.
