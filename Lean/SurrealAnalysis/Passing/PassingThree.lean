import SurrealAnalysis.Passing.PassingTwo
import SurrealAnalysis.Reduction.Chains
import SurrealAnalysis.Pairs.CoefficientProduct

/-! Correction 138. Use the real coordinate at the Archimedean scale
of the input and the two-clause pair relation of B087. -/
noncomputable section
universe u
namespace Dissertation.Passing
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
local notation "ι" => Ordinal.toSurreal

variable {a b d e : Surreal.{u}}

/-- Under Index x z this is the leading pair, including its actual coefficient. -/
def leadingPair (x z : Surreal.{u}) : ChainReview.Pair.{u} :=
  (z, (onto z).choose.coordinate x)

/-- The extra coefficient restriction applies only at ordinal exponents. -/
def upperCondition (x z : Surreal.{u}) : Prop :=
  ∀ n : Ordinal.{u}, z = ι n →
    (leadingPair x z).2 ∈ Set.Icc (-1) 1 ∧ ¬ dyadic (leadingPair x z).2

theorem leading_allowed (i : Index a e) (h : upperCondition a e) :
    ChainReview.Allowed (leadingPair a e) := by
  refine ⟨?_,fun n eq => (h n eq).2⟩
  let t := (onto e).choose
  change Scale.coeff a t ≠ 0
  rw [Scale.nonzero_iff,Scale.active_iff,t.weak.trunc_zero i.1]
  intro ht
  have sm := t.strict.symm (t.strict.close a)
  change ¬ Dom t.val (a - t.strict.trunc a) at sm
  rw [ht,_root_.sub_zero a] at sm
  exact sm i.2

/-- With an ordinal exponent the coefficient cannot equal one.
Monotonicity on this Archimedean class excludes every a ≥ ω^e. -/
theorem upper_cut (i : Index a e) (h : upperCondition a e) :
    a < ι (omega0 ^ alpha e) := by
  rcases (major e).eq_or_lt with he | he
  · obtain ⟨bound,nd⟩ := h _ he
    rw [← omega_ordinal,← he]
    apply lt_of_not_ge
    intro le
    let t := (onto e).choose
    have lower : 1 ≤ (leadingPair a e).2 := by
      rw [← Scale.coeff_one t]
      exact coord_mono (e := t) (Dom.refl _) i.1 le
    apply nd
    rw [le_antisymm bound.2 lower]
    exact ⟨0,1,by simp⟩
  · exact cmp (ppos _) i (ordinal_index _) he

/-- Under b < a and the two leading pair hypotheses, this is exactly
the trichotomy of Passing Theorem 3, with a single disjunction for signs. -/
theorem passing_three (ba : b < a) (ia : Index a e) (ib : Index b d)
    (hd : ∀ n : Ordinal.{u}, d ≠ ι n) (he : upperCondition a e) :
    Red b a ↔ a < 0 ∨ (0 < b ∧
      (d = e ∨ ChainReview.Red (leadingPair b d) (leadingPair a e))) := by
  rw [cell_test, and_iff_right ba]
  rcases le_or_gt b 0 with hb | pb
  · rw [(alpha_zero_iff b).mpr hb,emb_zero]
    simp [not_lt_of_ge hb]
  have pa := pb.trans ba
  have de : d ≤ e := le_of_not_gt fun g => ba.asymm (cmp pb ia ib g)
  have nd := (major d).lt_of_ne (hd _)
  rw [or_iff_right (not_lt_of_ge pa.le),and_iff_right pb,
      nonordinal_run pb ib nd,ChainReview.reduction_iff (leading_allowed ia he)]
  change a < ι (omega0 ^ alpha d) ↔ d = e ∨ (d < e ∧ alpha d = alpha e)
  constructor
  · intro small
    rcases de.eq_or_lt with eq | lt
    · exact Or.inl eq
    have le : omega0 ^ alpha e ≤ omega0 ^ alpha d :=
      ((run_iff pa ia).mpr le_rfl).trans (least small.le)
    exact Or.inr ⟨lt,(Dissertation.B049.mono de).antisymm
      ((opow_le_opow_iff_right one_lt_omega0).mp le)⟩
  · rintro (rfl | ⟨_,eq⟩)
    · exact upper_cut ia he
    · rw [eq]
      exact upper_cut ia he

private theorem neg_index (z : Surreal.{u}) : Index (-omegaMap z) z := by
  constructor <;> apply Dom.of_le <;> rw [abs_neg]

theorem negative_pair :
    Index (-omegaMap (-1 : Surreal.{u})) (-1) ∧
    Index (-omegaMap (-2 : Surreal.{u})) (-2) ∧
    Red (-omegaMap (-1 : Surreal.{u})) (-omegaMap (-2)) ∧
    ¬ ChainReview.Red (leadingPair (-omegaMap (-1 : Surreal.{u})) (-1))
      (leadingPair (-omegaMap (-2)) (-2)) := by
  have lt : (-2 : Surreal.{u}) < -1 := by norm_num
  have p := cmp (om_pos _) (om_index _) (om_index _) lt
  exact ⟨neg_index _,neg_index _,
    cell_test.mpr ⟨neg_lt_neg p,(neg_lt_zero.mpr (om_pos _)).trans_le (nonneg _)⟩,
    fun h => lt.asymm h.1⟩

theorem crossed_pair :
    Index (-omegaMap (-2 : Surreal.{u})) (-2) ∧
    Index (omegaMap (-1 : Surreal.{u})) (-1) ∧
    ChainReview.Red (leadingPair (-omegaMap (-2 : Surreal.{u})) (-2))
      (leadingPair (omegaMap (-1)) (-1)) ∧
    ¬ Red (-omegaMap (-2 : Surreal.{u})) (omegaMap (-1)) := by
  obtain ⟨⟨lt,shared⟩,no⟩ := opposite_signs
    (neg_lt_zero.mpr (om_pos (-2 : Surreal.{u}))) (om_pos (-1))
  exact ⟨neg_index _,om_index _,⟨lt,Or.inl shared⟩,no⟩

end Dissertation.Passing

#print axioms Dissertation.Passing.leading_allowed
#print axioms Dissertation.Passing.upper_cut
#print axioms Dissertation.Passing.passing_three
#print axioms Dissertation.Passing.negative_pair
#print axioms Dissertation.Passing.crossed_pair
