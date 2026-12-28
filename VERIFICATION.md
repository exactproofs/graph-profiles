# Verification report

*Exact realization and enumeration of induced subgraph profiles*

## Scope

The six statements in [StatementsAudit](lean/StatementsAudit.lean) cover the all-orders description of the limit set, its boundary curves, the zeta expression for the area, the two-term count and both normalized limits. They use the SimpleGraph model. Their specifications depend on Mathlib alone.

The other comparison covers [the order theorem and its supporting lemmas](logs/targets.txt). The three independently restated conclusions are the exact threshold for nonemptiness, the finite lower bound using the sharp threshold and the singleton case at zero slack. The direct positivity proof in [Reservation](lean/Reservation.lean) takes the empty edge set on the remaining vertices as a witness to the positivity of the pair count.

For general connected families the unconditional formal realization theorem uses a fixed positive margin. The quantitative result requires the rounding argument in the article. The enumeration for general families, the arbitrary second count, the passage from the finite gap sum to its integral lower bound, and the passages between real and rational cuts explained on S10 use written proofs.

## Lean build

A [clean build](logs/clean-build.log) compiled all **184 local modules** from source with Lean 4.14.0, warnings as errors, and a prebuilt Mathlib v4.14.0 with its dependencies. The build started in an empty local object directory and ran four jobs on one Intel Mac. The build script reported 774.0 seconds. The command took 774.50 seconds including startup and cleanup. The largest process reached 4.35 GiB of resident memory. These measurements exclude the search for examples, preparation of the documents, building Mathlib and the additional checks below.

The [per-module timings](logs/build.tsv) come from an earlier build of the identical Lean sources on this machine. Compiler invocations overlapped. These individual times cannot be summed to recover elapsed time.

The [axiom table](logs/axioms.tsv) records 1,016 queries for 1,010 distinct declarations, including definitions. Of the distinct declarations, 40 use no axioms. The remaining ones use only subsets of `propext`, `Classical.choice` and `Quot.sound`. A type may still have explicit mathematical hypotheses.

## Additional checks

| Test | Scope | Result |
|---|---|---|
| [Lean4Lean](logs/statements.log) | 6 modules for the separate statements and their proofs | 50 declarations accepted |
| [Lean4Lean](logs/new.log) | 11 modules for the minimum order in Theorem 17 | 82 declarations accepted |
| [Comparator](logs/main-comparison.log) | [Main statements](logs/statement-goals.txt) expressed with separate definitions | 6 of 6 matched |
| [Comparator](logs/signatures.log) | [Signatures](logs/targets.txt) generated from source headers | 42 of 42 matched |
| [Comparator](logs/reading.log) | [Separate restatements](logs/goals.txt) within the previous row | 3 of 3 matched |
| [NanoDa](logs/main-kernel.log) | Proofs of the main statements with dependencies | 49,695 declarations accepted |
| [NanoDa](logs/kernel.log) | Proofs of the other 42 targets with dependencies | 13,754 declarations accepted |

We checked that all 184 source files were identical to the ones used for the retained module objects and verified the digests of the five retained export streams. We then reran Lean4Lean on those objects and reran Comparator and NanoDa on the exports. The table gives the scope of each replay. Lean4Lean started from the imports listed with each module order in `logs/`. The logs mark 613 compiler records flagged unsafe or partial as `CODE`. These records are excluded from the declaration counts. NanoDa checked two exports that share dependencies. Their counts cannot be added. Comparator used the upstream type and axiom checks through a file driver with [28 fixed primitives](logs/primitives.txt). Missing proofs were allowed only in comparison inputs. The separate restatements reuse the underlying library definitions. The generated signatures can repeat an error in the original statement.

The [export digests](logs/streams.txt) and [tool revisions](logs/revisions.txt) identify this run. Raw exports, locally adapted external binaries and the comparison harness are outside the article archive. The included scripts reproduce the standard Lean build and the finite checks. The extra replays cover the specified subsets of the library. They do not establish priority, agreement with every informal assertion or acceptance by a journal.

## Finite checks

* [Direct test of Theorem 17](logs/check_window.log). All unmarked isomorphism classes through order seven were checked. The program counts labelings by edge row, forms groups by the whole clique vector, and matches neighbourhood sizes to distinct classes. For $0\le n\le7$, $3\le d\le8$, $1\le r\le8$, $0\le T\le8$, it checked 3,456 threshold cases, 372 applicable lower bounds and 72 singleton cases.
* [Small constructions](logs/check_certificates.log) check all 22 printed graphs and their marks on S8 against the Lean construction data. [Larger constructions](logs/check_finite.log) cover 5,504 blocks. [Variation](logs/check_variation.log) checks 462 blocks, 4,788 unions, 270 comparisons of profile sets and the five drawings.
* [Rows](logs/verify_rows.log) reproduce Table 2 and Figure 3. Counts include 124 triples and 65,537,440 extensions with multiplicities at order ten. [Exact arithmetic](logs/spotchecks.log) covers 400 arc checks and 99 substitutions.

Both components were rebuilt in isolation from TeX. Normalized text was compared page by page. Text extraction can miss graphics, spacing and the position of indices. The combined document contains all 41 pages in order. All 208 links and 31 bookmarks were checked. Each page of the combined file also matched its component when rendered at a height of 1,020 pixels. See the [reproduction instructions](README.md) for the required tools and commands.
