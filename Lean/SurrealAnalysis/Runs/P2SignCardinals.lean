import SurrealAnalysis.Runs.P2SignFacts
import SurrealAnalysis.NormalForms.P2CuestaReal

/-! Cardinalities of the two natural ordinal operations and of real multiples
of scales. The coefficient cut uses all dyadic tests. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B045 Dissertation.B045.Scale
open Dissertation.B047 (nu power nu_zero_iff onto)
open Dissertation.B060 (length length_ordinal length_zero length_neg length_add_le)
open Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Ordinal _root_.Order Cardinal
open scoped NaturalOps

variable {K : Cardinal.{u}} {a b : Ordinal.{u}} {e : Scale.{u}} {x : Surreal.{u}}

theorem succ_small (inf : ℵ₀ ≤ K) (h : a.card ≤ K) : (succ a).card ≤ K := by
  rw [card_succ]
  exact (Cardinal.add_le_max _ _).trans
    (max_le (max_le h (one_lt_aleph0.le.trans inf)) inf)

theorem strict_power (a : Ordinal.{u}) : a < omega0 ^ succ a :=
  (right_le_opow _ one_lt_omega0).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_succ _))

theorem nadd_card (inf : ℵ₀ ≤ K) (p : a.card ≤ K) (q : b.card ≤ K) :
    (a ♯ b).card ≤ K := by
  have m : (max a b).card ≤ K := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have t := strict_power (max a b)
  exact (card_le_card (principal_natural _ ((le_max_left _ _).trans_lt t)
    ((le_max_right _ _).trans_lt t)).le).trans (card_omega_power inf _ (succ_small inf m))

theorem bsup_card (inf : ℵ₀ ≤ K) (p : a.card ≤ K) (f : ∀ i < a, Ordinal.{u})
    (h : ∀ i hi, (f i hi).card ≤ K) : (bsup.{u,u} a f).card ≤ K :=
  Cardinal.card_le_iff.mpr (bsup_lt_ord_of_isRegular (isRegular_succ inf) (lt_succ_iff.mpr p)
    fun i hi => Cardinal.card_le_iff.mp (h i hi))

theorem nmul_card (inf : ℵ₀ ≤ K) (p : a.card ≤ K) (q : b.card ≤ K) :
    (a ⨳ b).card ≤ K := by
  induction a using Ordinal.induction generalizing b with
  | h a ia =>
    induction b using Ordinal.induction with
    | h b ib =>
      let s := fun i (_ : i < a) j (_ : j < b) => succ ((i ⨳ b) ♯ (a ⨳ j))
      have le : a ⨳ b ≤ bsup.{u,u} a (fun i hi => bsup.{u,u} b (s i hi)) := by
        by_contra! l
        obtain ⟨i,hi,j,hj,r⟩ := lt_nmul_iff.mp l
        have u := (Ordinal.le_bsup (s i hi) _ hj).trans
          (Ordinal.le_bsup (fun i hi => bsup.{u,u} b (s i hi)) _ hi)
        exact (lt_succ _).not_le (u.trans (le_self_nadd.trans r))
      refine (card_le_card le).trans (bsup_card inf p _ fun i hi =>
        bsup_card inf q _ fun j hj => succ_small inf (nadd_card inf ?_ ?_))
      · exact ia i hi ((card_le_card hi.le).trans p) q
      exact ib j hj ((card_le_card hj.le).trans q)

theorem int_small (h : length x < omega0 ^ a) (k : ℤ) :
    length (k * x) < omega0 ^ a := by
  have nat (n : ℕ) : length (n*x) < omega0 ^ a := by
    induction n with
    | zero => simpa using opow_pos a omega0_pos
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (length_add_le _ _).trans_lt (principal_natural _ ih h)
  cases k with
  | ofNat n => simpa using nat n
  | negSucc n => rw [Int.cast_negSucc,neg_mul,length_neg]; exact nat (n+1)

theorem dyad_small (h : length e.val < omega0 ^ a) (q : Dyad) :
    length (0 + q.scaled e) < omega0 ^ a := by
  rw [zero_add]
  exact int_small (part_small h q.n) q.k

theorem real_multiple (h : length e.val < omega0 ^ a) (r : ℝ) :
    length (e.val * real r) ≤ omega0 ^ a := by
  rw [← pure_eq]
  let L := fun q : ULift.{u} {q : Dyad // q.value < r} => 0 + q.down.val.scaled e
  let R := fun q : ULift.{u} {q : Dyad // r < q.value} => 0 + q.down.val.scaled e
  refine birth_of_simplest L R _ ?_ ?_ _ (fun q => dyad_small h q.down.val)
    (fun q => dyad_small h q.down.val)
  · intro i j
    exact bracket_separated e r 0 (coeff_zero e) _ ⟨i.down,rfl⟩ _ ⟨j.down,rfl⟩
  intro y l u
  apply (pure_cut e r).2 y
  exact ⟨by rintro _ ⟨q,rfl⟩; exact l ⟨q⟩,by rintro _ ⟨q,rfl⟩; exact u ⟨q⟩⟩

theorem real_card_le (inf : ℵ₀ ≤ K) (h : (length e.val).card ≤ K) (r : ℝ) :
    (length (e.val * real r)).card ≤ K :=
  (card_le_card (real_multiple (strict_power _) r)).trans
    (card_omega_power inf _ (succ_small inf h))

theorem term_card (inf : ℵ₀ ≤ K) (h : (length (power e)).card ≤ K) (x : Surreal.{u}) :
    (length (term x e)).card ≤ K := by
  rw [term_eq]
  apply real_card_le inf
  rw [← scale_value]
  exact (card_le_card (omega_upper _)).trans (card_omega_power inf _ h)

theorem support_card (inf : ℵ₀ ≤ K) (c : (nu x).card ≤ K)
    (d : ∀ e ∈ active x, (length (power e)).card ≤ K) : (length x).card ≤ K := by
  let f := fun i (hi : i < nu x) => length (term x (Blocks.key x i hi))
  have s : (bsup.{u,u} (nu x) f).card ≤ K :=
    bsup_card inf c f (fun i hi => term_card inf (d _ (Blocks.key_spec x hi).1) x)
  refine (card_le_card (support_bound _ _ ?_)).trans (nmul_card inf s c)
  intro e he
  have lt : (Dissertation.B047.supportScan x).before e < nu x :=
    (Dissertation.B047.supportScan x).inside _ he
  obtain ⟨a,b⟩ := Blocks.key_spec x lt
  have eq : Blocks.key x _ lt = e := ext_val (le_antisymm
      (le_of_not_gt fun g => ((Dissertation.B047.supportScan x).step _ _ a g).ne b)
      (le_of_not_gt fun g => ((Dissertation.B047.supportScan x).step _ _ he g).ne b.symm))
  exact (congrArg (fun d => length (term x d)) eq.symm).trans_le (Ordinal.le_bsup f _ lt)

end Dissertation.Phase2.Signs.Facts
