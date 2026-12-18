# Foundations for the Analysis of Surreal-Valued Genetic Functions

[**Revised dissertation · 399 pages**](main_v3.pdf) · [TeX by section](sections/) · [Lean library](Lean/SurrealAnalysis.lean) · [Corrections](sections/00_frontmatter/erratum.tex) · [License](LICENSE)

This is Alexander Berenbeim's revision of his dissertation, which was defended in October 2021.
The revision and formalization of the manuscript began in earnest back in 2022; this project was put on hold in 2024 due to personal and professional reasons requiring attention, in addition to the scope and complexity of the task.

Starting in 2025, I began to task large language models with helping to find the errors (brainos, described in the Foreword); starting in 2026, I determined that Lean4's MathLib had superior support for the project, and began tasking agents with formalizing the materials in the dissertation. I found that Anthropic models more consistently struggled with the formalization task, as they more consistently changed the statements. OpenAI models similarly would struggle, particularly around set/Class distinctions in the text.
Many results were rewritten after inspection.

Nonetheless, ChatGPT Astra 6.3 wrote most of the present Lean code, replacing the initial efforts to produce verification in Rocq, and earlier Opus and Fable efforts.
An appendix records 206 corrections, clarifications and revisions to the original.
The text is the author's own.
The revision has not had independent expert review at this time.

## Summary

The surreal numbers $\mathbf{No}$ form an ordered binary tree with a level for every ordinal. The birthday $\iota(x)$ is the level of $x$. Write $\mathbf{No}(\alpha)$ for the set of numbers with birthday less than $\alpha$. Van den Dries and Ehrlich proved that whenever $\alpha$ is an epsilon number, the whole tree $\mathbf{No}(\alpha)$ is an elementary substructure of $\mathbf{No}$ for the restricted analytic functions and the exponential.

The dissertation asks which heights $\alpha$ have this property when other *genetic functions* are added. These are functions defined by recursion on cuts, such as $\exp$ and $x\mapsto\omega^x$. The question has two parts.

**Which trees are closed under the functions?** Let $\varphi_\alpha$ be the Veblen functions, with $\varphi_1(\gamma)=\epsilon_\gamma$. The Veblen rank $VR(f)$ is the least $\alpha$ such that $f$ maps $\mathbf{No}(\epsilon_\gamma)$ into $\mathbf{No}(\varphi_{\alpha+1}(\gamma))$ for every $\gamma$. The Berenbeim–Veblen rank $BVR(f)$, new in this revision, is the least $\alpha$ such that $f$ maps each tree $\mathbf{No}(\varphi_{\alpha+1}(\gamma))$ into itself. Proposition C compares them when they are ordinals.

$$
VR(f)\le BVR(f)\le VR(f)+1
$$

Corollary 11 gives one bound that works for every function in a set of genetic constructions of the specified kind. The trees at the corresponding heights are then closed under all of these functions and their finite compositions.

**Which trees contain the witnesses?** Closure does not settle this. The revision constructs a genetic function $D$ that takes only the values $0$ and $1$ and has both ranks zero. It vanishes on all of $\mathbf{No}(\epsilon_0)$, and $D(\epsilon_0)=1$. The statement "$D$ is always zero" is therefore true in the first epsilon tree and false in the next.

Now let $A=\mathbf{No}(\alpha)$ and $B=\mathbf{No}(\beta)$ with $A\subseteq B$, both closed under the chosen functions. Proposition J says that $A$ is an elementary substructure of $B$ exactly when every formula with parameters in $A$ that has a witness in $B$ has one born before $\alpha$. Whether the complexity of the functions and the formula bounds these birthdays is open in general.

The revision also proves the following.

- **Theorem 49.** Let $\rho(x)$ be the leading Cantor monomial of $\iota(x)$. Then $\rho(ab)\le\rho(a)\cdot_s\rho(b)$ for all surreal numbers $a$ and $b$, where $\cdot_s$ is the natural product of ordinals. The same inequality for $\iota$ itself remains open.
- **Log-atomic maps.** The maps $\kappa$ and $\lambda$ of Berarducci and Mantova are genetic on all of $\mathbf{No}$, as Section 6.6 shows. The companion result labeled Proposition Z in the full edition classifies the trees closed under either map. Its Lean proof is linked below. The positive heights are exactly $\varphi_2(\gamma)$ and $\varphi_2(\gamma)+1$.
- **Proposition BM1.** The Berarducci–Mantova derivative maps every epsilon tree into itself. Whether it is a genetic function remains open.

Two substantial claims of the original are withdrawn. A function of Veblen rank $\alpha\gt 0$ need not preserve the trees of height $\varphi_{\alpha+1}(\gamma)$, although $\varphi_{\alpha+2}(\gamma)$ suffices. An entire genetic function need not be strongly tame, and the unit step is a counterexample.

The [Foreword](sections/00_frontmatter/foreword.tex#L231) on pages 9–10 explains what survives when a tree is truncated. The [branch argument](sections/07_conclusion_and_future_research/01_further_results_for_t_g_furtherresultstg.tex#L70) on pages 188–190 separates the persistence of one witness from a sign requirement on every new predecessor pair.

## Reading the dissertation

Page and theorem numbers refer to the [PDF in this repository](main_v3.pdf).

| Where to start | What to look for |
| --- | --- |
| [Foreword](sections/00_frontmatter/foreword.tex), pp. 3–12 | The history of the project, the two questions above and the main changes |
| [Section 3.1](sections/03_properties_of_genetic_functions/01_genetic_functions_geneticdefinable.tex), pp. 96–111 | The definition of a genetic function, and when a recursive rule gives the same value for every presentation of its argument |
| [Section 4.2](sections/04_pseudo_absolute_values_and_descriptive_functions/02_the_surd_pseudo_absolute_value_surdpav.tex), p. 119, and [Section 9.8](sections/08_addendums/16_surd_product_proof.tex), p. 234 | Theorem 49 and its proof |
| [Section 5](sections/05_veblen_hierarchy_and_rank/00_section.tex), pp. 124–145 | The two ranks, Proposition C (p. 135) and Corollary 11 (p. 137) |
| [Section 6](sections/06_examples_of_genetic_functions/00_section.tex), pp. 146–172 | Ranks of $\exp$, $\log$, $\kappa$, $\lambda$ and the Berarducci–Mantova derivative |
| [Section 7](sections/06_examples_of_genetic_functions/09_retained_revision_tg.tex), pp. 173–184 | Theories of genetic functions, and why truth in one tree need not pass to a larger one |
| [Section 9.4](sections/08_addendums/10_witness_complexity.tex), pp. 220–227 | Proposition J (p. 221) and the function $D$ (p. 224) |
| [Section 9.7](sections/08_addendums/15_preimage_heights.tex), pp. 232–234 | Propositions X and Y on surjections and preimage birthdays |
| [Appendix](sections/00_frontmatter/erratum.tex), pp. 241–394 | Each correction, with the original wording and the reason for the change |

Companion papers will treat simultaneous adjunction, compounds and natural-grid extensions, and the full classification of invariant heights for the log-atomic maps. The manuscript reserves proposition letters P, V, W and Z for these results. Their formal work remains available in this library.

## The Lean library

The [library](Lean/) is written in Lean 4 over Mathlib's surreal numbers. It has 669 proof modules in 46 topic folders. Each folder has an import file of the same name.

| Result | Declaration | What it assumes |
| --- | --- | --- |
| Theorem 49 | [`Dissertation.B052.surd_product`](Lean/SurrealAnalysis/Surds/SurdProduct.lean) | Nothing further |
| Proposition C | [`Dissertation.SurdReview.bridge`](Lean/SurrealAnalysis/Ranks/Ranks.lean) | Nothing further |
| Corollary 11 | [`Dissertation.Phase2.Signs.Admission.family_bound`](Lean/SurrealAnalysis/RecursiveBounds/P2SignAdmission.lean) | Each function is built by the formal version of the rules in Section 3.1 |
| Proposition J | [`Dissertation.Phase2.Witness.criterion`](Lean/SurrealAnalysis/Witnesses/P2WitnessCriterion.lean) | Set-sized structures, with birthdays given by an ordinal-valued function |
| The function $D$, p. 224 | [`Dissertation.Phase2.Witness.Delay.failed_transfer`](Lean/SurrealAnalysis/Transfer/P2WitnessCounterexample.lean) | Nothing further |
| $\kappa$ and $\lambda$ are genetic, p. 161 | [`Dissertation.Phase2.AtomicAdmission.both_generated`](Lean/SurrealAnalysis/Atomic/P2AtomicAdmission.lean) | Nothing further |
| Proposition Z | [`Dissertation.Phase2.Signs.Atomic.Concrete.spectrum`](Lean/SurrealAnalysis/Atomic/P2AtomicSpectrum.lean) | Laws of $\exp$ and $\log$, including closure of the epsilon trees under both |
| Proposition BM1 | [`Dissertation.Phase2.Paths.both_zero`](Lean/SurrealAnalysis/Paths/P2BMRanks.lean) | A theorem of Berarducci and Mantova on nested truncation, and two bounds proved by hand in the text |
| [Strong tameness](Lean/SurrealAnalysis/Tameness/P2StrictSamples.lean) | After Theorem 54, count adjacent sample points crossing or touching a level. The Lean criterion assumes that the endpoint order separates lower cuts. |
| [Branch extension](Lean/SurrealAnalysis/Transfer/P2BranchExtension.lean) and [limit branches](Lean/SurrealAnalysis/Transfer/P2BranchLimit.lean) | Compare a fixed predecessor witness with continuous Left terms that all fail at the first omitted ordinal. |

The folders follow the dissertation roughly as below.

| Part of the dissertation | Folders in [Lean/SurrealAnalysis](Lean/SurrealAnalysis/) |
| --- | --- |
| Games, trees, cuts and limits (1–2.4) | `Games`, `Embeddings`, `Trees`, `Cuts`, `LocalCuts`, `Gaps`, `Limits`, `Initial` |
| Normal forms, fields and model theory (2.3, 2.7, 2.8, 9.2) | `NormalForms`, `Nested`, `NestedRank`, `Fields`, `BirthdayFields`, `RealAlgebra`, `Marker`, `Existential` |
| Sign sequences and reduction (2.5, 9.1) | `Runs`, `Reduction`, `Passing`, `Translation` |
| Genetic functions (3) | `Adjunction`, `Uniformity`, `Compounds`, `Ancestors` |
| Product bounds (4, 9.6, 9.8) | `Majorants`, `Packing`, `Pairs`, `Prefixes`, `Surds` |
| Ranks (5, 9.3, 9.5) | `Hierarchy`, `Ranks`, `RecursiveBounds`, `Tameness` |
| Examples (6) | `Exponential`, `Ordinals`, `Inverses`, `Atomic`, `AtomicHeights`, `Paths` |
| Theories and witnesses (7, 8, 9.4, 9.7, 9.9) | `FirstWitness`, `Witnesses`, `Hulls`, `Theories`, `Transfer`, `Preimages`, `ExponentTheory` |

On 18 December 2026 the public library audit rebuilt 498 modules and reused 218 unchanged modules. It replayed 13,420 safe declarations and checked 4,336 required names. The replay used only the axioms `propext`, `Classical.choice` and `Quot.sound`.

A Lean proof establishes its statement under the hypotheses written there. The library does not cover the whole dissertation. Of the 304 definitions and results in the full review edition’s inventory, 43 still depend on an added hypothesis, a cited theorem or a step argued by hand. The surrounding prose is not counted. The cited inputs include Gonshor's rules for sign sequences, Stengle's theorem in real algebra, Ehrlich's results on universal models, and the closure of epsilon trees under $\exp$ and $\log$ due to van den Dries and Ehrlich.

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

## Build

### Dissertation

With a full TeX Live installed, run the following command in the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error sections/main_v3.tex
```

### Lean

Install [elan](https://github.com/leanprover/elan), which fetches Lean 4.13.0 for this project. Then download the compiled Mathlib files and build the library.

```sh
cd Lean
lake exe cache get
lake build
```

On recent versions of macOS the second command can stop with the message `__DATA_CONST segment missing SG_READ_ONLY flag`. Run the same tool through the Lean interpreter instead.

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
```

To build a single topic, name its import file, as in `lake build SurrealAnalysis.Surds`.

## Using the library

Save a file such as `Example.lean` in the `Lean` directory.

```lean
import SurrealAnalysis.Surds
import SurrealAnalysis.Ranks

#check @Dissertation.B052.surd_product
#print axioms Dissertation.B052.surd_product
#check @Dissertation.SurdReview.bridge
```

After the two topics are built, run `lake env lean Example.lean` there. Lean prints each statement with its hypotheses, and the axioms used by the first. Module names follow the folders. Declaration names keep the older namespaces shown in the table above.

## Corrections

[Open an issue](https://github.com/logostheorist/foundations_for_surreal_analysis/issues) with the page or theorem number, or the Lean declaration, and the step in question. Please include the commit hash.
