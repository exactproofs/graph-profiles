# Exact realization and enumeration of induced subgraph profiles

Alexander Bogdanov

[Article with supplement](graph-profiles-submission.pdf) · [Article](graph-profiles.pdf) · [Supplement](graph-profiles-supplement.pdf) · [Verification report](VERIFICATION.md)

The two components have separate [article](graph-profiles.tex) and [supplement](graph-profiles-supplement.tex) sources. Each source compiles on its own. All local Lean modules and proof inputs are included. Run the commands below from the extracted directory.

## Where to start

* For exact realization, [GraphCounts.lean](lean/GraphCounts.lean) treats the fixed-margin problem. The quantitative margin in Theorem 1 uses the written rounding argument in Lemma 5. Theorem 2 and the general second count in Theorem 3 have proofs in the article.
* For edges and cliques, read [Statements.lean](lean/Statements.lean) and [Scope.lean](lean/Scope.lean) first. They specify the counting problem and limiting region without the construction. [ProfileBridge](lean/ProfileBridge.lean), [RegionBridge](lean/RegionBridge.lean) and [CountBridge](lean/CountBridge.lean) prove the six statements listed in [StatementsAudit](lean/StatementsAudit.lean). [AreaCounts](lean/AreaCounts.lean) connects the measured area to the two-term formula for each fixed order at least three. The lower bound from the integrated gaps in Theorem 12 has a written proof.
* For prescribed components and marked cliques, [BResult](lean/BResult.lean) gives the component limits. [PaperTargets](lean/PaperTargets.lean) defines the set of attainable pairs and the quantifiers for Theorem 17. [OrderTargets](lean/OrderTargets.lean) specifies the small-order corrections. See [OrderBridge](lean/OrderBridge.lean) and [Reservation](lean/Reservation.lean) for the sharp threshold, the singleton case and the bound at and above the threshold.
* The supplementary proofs of Proposition 10 and Theorem 15 are on S5–S7. The small cases of Theorem 17 are on S8–S9. Page S10 explains the rational inequalities for Theorem 15. Page S11 is a guide to the independent statements and the minimum order.

## Reproducing the checks

Python 3.10 or later with assertions enabled is required. The reference text was extracted with pypdf 6.19.0 without its optional fontTools package. In that configuration pypdf may warn about Type 1 fonts. The text digests depend on this environment. A different font decoder can change extracted symbols. The full document rebuild uses Tectonic 0.17.0 with cached LaTeX resources. The enumeration scripts use Node.js without external packages. The recorded run used Node.js 26.7.0. The check scripts themselves use no network access.

```sh
python3 -B verify.py
python3 -B verify.py --finite --rebuild
```

The first command checks the combined PDF against its two components, including the link destinations and page labels. It also verifies the recorded file digests, the local import graph, the inventory of axiom reports and normalized text on each PDF page. The second runs the finite checks and rebuilds each document in a separate empty directory. Omit `--rebuild` to use the supplied PDFs. Differences in TeX resources or PDF extraction can affect this comparison. Text extraction can miss changes to graphics and the distinction between superscripts and subscripts. Use the original checksums and inspect the typeset formulas when comparing editions.

To assemble a single PDF from separately compiled components in a working copy, use `python3 -B combine.py`. To verify the supplied file without rewriting it, use `python3 -B combine.py --check`. The original checksums refer to the distributed files.

For a check using only the Python standard library and the recorded enumerations, run the following commands.

```sh
python3 -IB spotchecks.py
python3 -IB verify_rows.py
python3 -IB check_variation.py
python3 -IB check_certificates.py
python3 -IB check_finite.py
python3 -IB check_window.py
```

The option `--finite` additionally runs `rows.mjs` and `ten.mjs` and compares both output tables with the stored JSON. The witness test reads all 22 graphs in Part III directly from the supplement. Both printed copies of the correction table are checked. The separate check in `check_window.py` enumerates unmarked isomorphism classes through order seven, groups them by the full vector of clique counts and uses bipartite matching to obtain distinct representatives for the prescribed neighbourhood sizes.

## Clean proof build

Use Lean 4.14.0 (commit prefix `410fab728470`) and a built Mathlib v4.14.0 checkout (commit prefix `4bbdccd`) with its pinned dependencies. Set `MATHLIB` to the checkout root and put the matching `lean` executable on the search path.

```sh
python3 -IB check_lean.py "$MATHLIB" --jobs 1
```

Each local module is compiled from source in a fresh temporary tree with warnings treated as errors. The search path contains that tree, Mathlib and its packages. The script compares the resulting declaration names and sets of axiom dependencies with [the recorded table](logs/axioms.tsv). The table includes repeated queries in different modules. Use more jobs only if sufficient memory is available. The file [build.tsv](logs/build.tsv) records elapsed time and peak resident memory for each compiler invocation on the verification host.
