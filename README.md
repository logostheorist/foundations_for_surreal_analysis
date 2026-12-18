# Foundations for the Analysis of Surreal-Valued Genetic Functions

**Alexander Berenbeim** · [Revised dissertation](main_v3.pdf) · [TeX sources](sections/main_v3.tex) · [Lean library](Lean/SurrealAnalysis.lean) · [License](LICENSE)

Which first-order truths survive when we cut off the surreal tree at an ordinal height? A function can take only the values 0 and 1 and still keep its first 1 out of reach of an entire tree. A bound on output birthdays answers a different question from a bound on the birthdays of witnesses.

The Foreword introduces this distinction. The appendix records the repairs to the accepted dissertation. The public edition keeps the proofs used in the text, including the direct proof of the surd product inequality. The stronger product inequality for birthdays and a general uniform witness estimate remain open.

## Changes through Correction 206

The [Foreword](sections/00_frontmatter/foreword.tex#L230) on pages 9–10 explains what survives when a tree is truncated. The [branch argument](sections/07_conclusion_and_future_research/01_further_results_for_t_g_furtherresultstg.tex#L70) on pages 188–190 separates the persistence of one witness from a sign requirement on every new predecessor pair.

## Reading the proofs

The [Lean 4 package](Lean) extends a pinned version of Mathlib. Each topic has an import file and a directory of the same name. The files retain their original declaration namespaces. This is an independent project. Inclusion in upstream Mathlib would require separate review and porting.

| Start with | What to inspect |
| --- | --- |
| [First witnesses](Lean/SurrealAnalysis/FirstWitness/FirstWitnessHeight.lean) | Compare `finite_terms` with `projection`. Only the second asks when cutting down the possible answers preserves the parameters with an answer. |
| [Games](Lean/SurrealAnalysis/Games.lean) and [compounds](Lean/SurrealAnalysis/Compounds.lean) | Compare equal game values with rules that depend on the options of their representatives. |
| [Lurie's embedding argument](Lean/SurrealAnalysis/Embeddings/P2CuestaUniversal.lean) | `universal_embedding` extends an order-preserving and order-reflecting additive embedding of a subgroup into games. |
| [Gonshor's sign rules](Lean/SurrealAnalysis/Runs/P2SignOmegaGrouped.lean) | `omega_grouped` derives the grouped word assuming the individual sign rule. |
| [Products](Lean/SurrealAnalysis/Surds/SurdProduct.lean) | Theorem 49. See `surd_product` for arbitrary supports and `uniform_prefixes` for a single finite multiplier. |
| [Ranks](Lean/SurrealAnalysis/Ranks.lean) and [recursion](Lean/SurrealAnalysis/RecursiveBounds.lean) | Veblen rank measures growth on fixed epsilon inputs. Berenbeim–Veblen rank controls preservation at a tail of levels. |
| [Berarducci–Mantova paths](Lean/SurrealAnalysis/Paths/P2PathDescent.lean) | `native_summability` assumes atomic bases and the strict rank equation. The global derivation theorem remains a cited input. |
| [Log-atomic maps](Lean/SurrealAnalysis/Atomic/P2AtomicAdmission.lean) | The two individual genetic adjunctions for κ and λ appear in `kappa_generated` and `lambda_generated`. |
| [Derivative ranks](Lean/SurrealAnalysis/Paths/P2BMRanks.lean) | The rank proof `both_zero` takes separate hypotheses on hits and support. Genetic admission of the derivative remains open. |
| [Strong tameness](Lean/SurrealAnalysis/Tameness/P2StrictSamples.lean) | After Theorem 54, count adjacent sample points crossing or touching a level. The Lean criterion assumes that the endpoint order separates lower cuts. |
| [Branch extension](Lean/SurrealAnalysis/Transfer/P2BranchExtension.lean) and [limit branches](Lean/SurrealAnalysis/Transfer/P2BranchLimit.lean) | Compare a fixed predecessor witness with continuous Left terms that all fail at the first omitted ordinal. |
| [Witnesses](Lean/SurrealAnalysis/Witnesses.lean) and [theories](Lean/SurrealAnalysis/Theories.lean) | Compare tests for a selected family of formulas with the criterion for elementarity. |

Companion papers will treat simultaneous adjunction, compounds and natural-grid extensions, and the full classification of invariant heights for the log-atomic maps. The manuscript reserves proposition letters P, V, W and Z for these results. Their formal work remains available in this library.

## Build

From the repository root with a TeX distribution including latexmk and BibTeX, and with elan available for Lean, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error sections/main_v3.tex
cd Lean
lake exe cache get
lake build SurrealAnalysis
```

For a smaller build use `lake build SurrealAnalysis.FirstWitness` in the package directory. In a downstream Lean project with this package available, use `import SurrealAnalysis.FirstWitness` or import an individual module. The package pins Lean 4.13.0 and Mathlib `d7317655e2826dc1f1de9a0c138db2775c4bb841`.

## What was verified

The December 18, 2026 update through Correction 206 rebuilt 498 modules with warnings treated as errors and reused 218 unchanged modules from the earlier audit. The replay checked the full public library over its external imports, verified each required name in its defining module and collected the axioms used. These checks used local pinned dependencies. The public TeX sources built a 398-page PDF with all references and citations resolved.

| Scope | Result |
| --- | --- |
| Proof modules | 669 |
| Import files | 46 topics and one root |
| Safe declarations replayed | 13,420 |
| Required names checked | 4,336 |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` |

A checked implication keeps every hypothesis in its statement. The mathematical review accepted published results and local hand arguments. The initial review covered 302 core items in the full edition. It recorded 29 conditional items, four partial items and eight cited inputs. These counts include the companion material and exclude other prose. They do not measure the proportion of the dissertation proved in Lean.

<details>
<summary>The 41 qualifications recorded at the close of that review</summary>

| Item | Evidence | Input or remaining step |
| --- | --- | --- |
| [Theorem 2 · 01 line 305](sections/01_introduction/01_background.tex#L305) | conditional | Real closed field transfer for the arctangent tests |
| [Theorem 5 · 02 line 20](sections/02_surreal_number_preliminaries/03a_restored_hahn_subgroups.tex#L20) | cited | Ehrlich–Kaplan Theorem 1 |
| [Definition · 02 line 28](sections/02_surreal_number_preliminaries/05_nested_truncation_and_standard_forms.tex#L28) | conditional | BM00 4.26 on the strict nonzero relation |
| [Theorem 20 · 02 line 37](sections/02_surreal_number_preliminaries/10_preliminary_sign_sequences_and_reductions_prelimss.tex#L37) | conditional | Gonshor 5.11(a) |
| [Theorem 21 · 02 line 62](sections/02_surreal_number_preliminaries/10_preliminary_sign_sequences_and_reductions_prelimss.tex#L62) | conditional | Gonshor 5.12(a) |
| [Theorem 22 · 02 line 70](sections/02_surreal_number_preliminaries/10_preliminary_sign_sequences_and_reductions_prelimss.tex#L70) | cited | Gonshor 5.12(c) |
| [Corollary 1 · 02 line 74](sections/02_surreal_number_preliminaries/10_preliminary_sign_sequences_and_reductions_prelimss.tex#L74) | conditional | Identification of reduced blocks with the actual word |
| [Theorem 23 · 02 line 80](sections/02_surreal_number_preliminaries/10_preliminary_sign_sequences_and_reductions_prelimss.tex#L80) | conditional | Base omega signs and the level-one application |
| [Corollary 2 · 02 line 128](sections/02_surreal_number_preliminaries/10_preliminary_sign_sequences_and_reductions_prelimss.tex#L128) | conditional | Base omega signs for the transfinite construction |
| [Definition · 02 line 3](sections/02_surreal_number_preliminaries/13_preliminary_real_algebraic_geometry_rag.tex#L3) | conditional | Real closed field elimination with parameters |
| [Theorem 36 · 02 line 34](sections/02_surreal_number_preliminaries/13_preliminary_real_algebraic_geometry_rag.tex#L34) | conditional | Stengle prime-point input |
| [Corollary 4 · 02 line 133](sections/02_surreal_number_preliminaries/13_preliminary_real_algebraic_geometry_rag.tex#L133) | conditional | Stengle input and real closed scalar squares |
| [Theorem 37 · 02 line 143](sections/02_surreal_number_preliminaries/13_preliminary_real_algebraic_geometry_rag.tex#L143) | conditional | Stengle input for the alternative proof |
| [Theorem 39 · 02 line 147](sections/02_surreal_number_preliminaries/14_preliminary_model_theory_with_classes_prelim_mtwithclasses.tex#L147) | cited | Ehrlich 1989 Theorems 1 and 2 |
| [Corollary D · 05 line 205](sections/05_veblen_hierarchy_and_rank/00_section.tex#L205) | conditional | Exponential closure of epsilon trees |
| [Proposition 15 · 05 line 216](sections/05_veblen_hierarchy_and_rank/00_section.tex#L216) | conditional | Exponential closure of epsilon trees |
| [Definition · 06 line 203](sections/06_examples_of_genetic_functions/03_exp_log_and_the_g_function_explogg.tex#L203) | partial | Monomial cut identification and analytic evaluation |
| [Proposition 23 · 06 line 232](sections/06_examples_of_genetic_functions/03_exp_log_and_the_g_function_explogg.tex#L232) | conditional | Positive logarithm closure on epsilon trees |
| [Theorem 58 · 06 line 280](sections/06_examples_of_genetic_functions/03_exp_log_and_the_g_function_explogg.tex#L280) | partial | Identification of the two uniform rules on scales |
| [Proposition 26 · 06 line 12](sections/06_examples_of_genetic_functions/06_the_log_atomic_numbers_and_maps.tex#L12) | conditional | Two epsilon-tree closures for the atomic laws |
| [Proposition 29 · 06 line 2](sections/06_examples_of_genetic_functions/06a_restored_kappa_rank.tex#L2) | conditional | Two epsilon-tree closures for κ |
| [Proposition 30 · 06 line 76](sections/06_examples_of_genetic_functions/06_the_log_atomic_numbers_and_maps.tex#L76) | conditional | Atomicity of κ for the subclass conclusion |
| [Theorem 59 · 06 line 108](sections/06_examples_of_genetic_functions/06_the_log_atomic_numbers_and_maps.tex#L108) | conditional | Two epsilon-tree closures for the concrete characterization |
| [Proposition 31 · 06 line 2](sections/06_examples_of_genetic_functions/06b_restored_lambda_rank.tex#L2) | conditional | Two epsilon-tree closures for λ |
| [Theorem 60 · 06 line 2](sections/06_examples_of_genetic_functions/06c_restored_log_atomic_closure.tex#L2) | conditional | Closures for both pointwise estimates |
| [Definition · 06 line 38](sections/06_examples_of_genetic_functions/07_partial_bm_bmderivative.tex#L38) | conditional | Atomicity of negative κ values |
| [Definition · 06 line 49](sections/06_examples_of_genetic_functions/07_partial_bm_bmderivative.tex#L49) | partial | Concrete pre-derivation and global sum |
| [Theorem 61 · 06 line 84](sections/06_examples_of_genetic_functions/07_partial_bm_bmderivative.tex#L84) | conditional | Atomic bases and the strict nested rank equation |
| [Theorem 62 · 06 line 120](sections/06_examples_of_genetic_functions/07_partial_bm_bmderivative.tex#L120) | conditional | Atomic bases for the concrete restriction |
| [Corollary 13 · 06 line 336](sections/06_examples_of_genetic_functions/07_partial_bm_bmderivative.tex#L336) | cited | BM00 6.32 for the global derivation |
| [Proposition H4 · 06 line 289](sections/06_examples_of_genetic_functions/09_retained_revision_tg.tex#L289) | conditional | Ordered-field transfer, selection, rays and real parameters |
| [Theorem 64 · 06 line 363](sections/06_examples_of_genetic_functions/09_retained_revision_tg.tex#L363) | conditional | Marked-span inputs and Class framework |
| [Corollary 15 · 06 line 387](sections/06_examples_of_genetic_functions/09_retained_revision_tg.tex#L387) | partial | ZFC coding and satisfaction argument by hand |
| [Theorem 65 · 07 line 8](sections/07_conclusion_and_future_research/02_original_motivation_model_complete_theories_originalmotivation.tex#L8) | cited | Ehrlich 1989 Theorem 2 |
| [Lemma 19 · 07 line 11](sections/07_conclusion_and_future_research/02_original_motivation_model_complete_theories_originalmotivation.tex#L11) | cited | Ehrlich 1989 Lemma 1 |
| [Lemma 21 · 08 line 184](sections/08_addendums/03_intervals_of_reduction.tex#L184) | conditional | Gonshor 5.11(a) for image lengths |
| [Corollary 22 · 08 line 207](sections/08_addendums/03_intervals_of_reduction.tex#L207) | conditional | Gonshor 5.11(a) for strict image descent |
| [Theorem 77 · 08 line 10](sections/08_addendums/04_model_complete_theories_of_the_surreal_numbers_with_genetic_function_somemodeltheory.tex#L10) | cited | Ehrlich initial representation |
| [Theorem 81 · 08 line 5](sections/08_addendums/08_real_closed_fields_with_exponentiation.tex#L5) | cited | van den Dries–Ehrlich with erratum |
| [Proposition N · 08 line 250](sections/08_addendums/10_witness_complexity.tex#L250) | conditional | Ordered-field transfer, selection and real parameters |
| Proposition Z (companion paper) | conditional | Two epsilon-tree closures for the concrete spectrum |

</details>
