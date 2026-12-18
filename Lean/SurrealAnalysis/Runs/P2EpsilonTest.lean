import SurrealAnalysis.Runs.P2BlockCriterion

/-! At level zero the prefix theorem comes from the omega cut itself.
As in Stretch.start_image, use the actual boundaries even at limits. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.BlockCriterion
open Ordinal _root_.Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero)
open Dissertation.SurdReview (Prior prior_shorter omegaMap)
open Stretch Veblen Pairs Omega
local notation "pairs" => Dissertation.B045.phi
variable {x y : Surreal.{u}} {i : Ordinal.{u}}

theorem omega_prior (p : Prior x y) : Prior (Phi 0 x) (Phi 0 y) := by
  rw [phi_base]
  exact Dissertation.CutReview.om_prior p

theorem omega_prefix (p : Extends x y) : Extends (Phi 0 x) (Phi 0 y) := by
  rcases eq_or_ne x y with rfl|n
  · exact extends_refl _
  exact (omega_prior ⟨p,n⟩).1

theorem omega_next (p : Extends x y) (g : length (Phi 0 x) < length (Phi 0 y)) :
    (word (Phi 0 y)).plus (length (Phi 0 x)) = (word y).plus (length x) := by
  have r : Prior x y := ⟨p,fun e => g.ne (congrArg (fun z => length (Phi 0 z)) e)⟩
  exact (branch (canonical_hierarchy.strict 0) r (omega_prior r)).symm

theorem middle_image (law : Law.{u} 0)
    (e : start (word (Phi 0 x)) i = length (boundary 0 x i)) :
    middle (word (Phi 0 x)) i = length (Phi 0 (mid x i)) := by
  rw [middle,e]
  apply seek_end (first_image law x i) (omega_prefix (pre_mid _ _))
  intro g
  rw [omega_next (pre_mid _ _) g]
  have r : Prior (mid x i) x :=
    ⟨pre_mid _ _,fun b => g.ne (congrArg (fun z => length (Phi 0 z)) b)⟩
  have u := prior_shorter r
  rw [len_mid] at u ⊢
  exact mid_minus _ u

theorem start_image (law : Law.{u} 0) (l : i ≤ pairs x) :
    start (word (Phi 0 x)) i = length (boundary 0 x i) := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp [boundary]
  | H₂ i ih =>
    rw [start_succ]
    change seek _ true (middle _ i) = _
    rw [middle_image law (ih ((le_succ _).trans l)),boundary,if_neg (Ordinal.succ_ne_zero _)]
    apply seek_end (last_image law x i) (omega_prefix (pre_before _ _))
    intro g
    rw [omega_next (pre_before _ _) g]
    have r : Prior (before x (succ i)) x :=
      ⟨pre_before _ _,fun b => g.ne (congrArg (fun z => length (Phi 0 z)) b)⟩
    have u := prior_shorter r
    rw [len_before] at u ⊢
    exact end_plus _ u
  | H₃ i lim ih =>
    have m : Monotone (fun k => length (before x k)) := by
      intro b c g
      simp only [len_before]
      exact start_mono _ g
    have u : UnionAt (fun k : Set.Iio i => before x k.val) (before x i) := by
      constructor
      · intro k
        have g := k.property.trans_le l
        have b : length (before x k) < length (before x (succ k.val)) := by
          rw [len_before,len_before]
          exact advances _ ((active _).mp (g.trans_eq (size_eq_count _).symm))
        have r := b.trans_le (m (succ_le_iff.mpr k.property))
        exact prior_iff.mpr ⟨shorter_of_common (pre_before _ _) (pre_before _ _) r.le,r⟩
      intro j g
      rw [len_before,start_limit _ lim] at g
      obtain ⟨k,b⟩ := Ordinal.lt_iSup.mp g
      exact ⟨k,by rw [len_before]; exact b⟩
    rw [boundary,if_neg lim.pos.ne',(law.cont lim u).size,start_limit _ lim]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro k
      rw [ih _ k.property (k.property.le.trans l),boundary]
      refine le_trans ?_ (Ordinal.le_iSup (fun j : Set.Iio i => length (Phi 0 (before x j))) k)
      split
      · simp
      exact le_rfl
    apply Ordinal.iSup_le
    intro k
    have g := lim.succ_lt k.property
    refine le_trans ?_ (Ordinal.le_iSup (fun j : Set.Iio i =>
      start (word (Phi 0 x)) j) ⟨_,g⟩)
    rw [ih _ g (g.le.trans l),boundary,if_neg (Ordinal.succ_ne_zero _)]
    exact (omega_prefix (shorter_of_common (pre_before _ _)
      (pre_before _ _) (m (le_succ k.val)))).1


theorem pair_counts (law : Law.{u} 0) (hx : x ≠ 0) :
    pairs (Phi 0 x) = pairs x := by
  have test (y : Surreal.{u}) (j : Ordinal.{u}) :
      j < pairs y ↔ start (word y) j < length y := by
    rw [Dissertation.B045.phi,← size_eq_count]; exact active _
  have fin : before x (pairs x) = x := by
    apply prefix_unique (pre_before x _) (extends_refl x)
    rw [len_before,Dissertation.B045.phi,← size_eq_count,start_size]; rfl
  have ne : pairs x ≠ 0 := by
    intro e
    apply hx
    exact length_eq_zero_iff.mp (by
      have r := len_before x (pairs x)
      rw [fin,e,start_zero] at r
      exact r)
  apply le_antisymm <;> apply le_of_not_gt <;> intro g
  · have l := (test _ _).mp g
    rw [start_image law le_rfl,boundary,if_neg ne,fin] at l
    exact lt_irrefl _ l
  have l := (test _ _).mp g
  have p := omega_prior (prior_iff.mpr ⟨pre_before x _,(len_before _ _).trans_lt l⟩)
  have b := prior_shorter p
  have e := start_image law g.le
  rw [boundary] at e
  have w : start (word (Phi 0 x)) (pairs (Phi 0 x)) = length (Phi 0 x) := by
    rw [Dissertation.B045.phi,← size_eq_count,start_size]; rfl
  rw [w] at e
  split at e
  · rw [length_zero] at e
    exact b.not_le (e.trans_le (Ordinal.zero_le _))
  exact b.ne e.symm

theorem pair_lengths (law : Law.{u} 0) (l : i < pairs x) :
    alpha (Phi 0 x) i = left 0 x i ∧ beta (Phi 0 x) i = right 0 x i := by
  have u := start_image law l.le
  have v := start_image law (succ_le_iff.mpr l)
  rw [boundary,if_neg (Ordinal.succ_ne_zero _)] at v
  rw [alpha,beta,middle_image law u,u,v]
  constructor
  · rw [(first_image law x i).size,Ordinal.add_sub_cancel]
  rw [(last_image law x i).size,Ordinal.add_sub_cancel]

theorem omega_test (base : BaseRule.{u}) (hx : x ≠ 0) :
    omegaMap x = x ↔ ∀ i < pairs x,
      ((i = 0 ∨ alpha x i ≠ 0) →
        omega0 ^ alpha x i = alpha x i ∧ earlier x i < alpha x i) ∧
      ∃ r, beta x i = (omega0 ^ (gamma x i + 1)) ^ omega0 * r := by
  rw [← phi_base]
  have l := law_zero base
  have c := pair_counts l hx
  have u := criterion x (Phi 0 x) (fun j => j = 0 ∨ alpha x j ≠ 0)
    (omega0 ^ ·) (minus 0) (isNormal_opow one_lt_omega0)
    (fun j => ⟨j,rfl⟩) (minus_pos 0)
  rw [c,min_self] at u
  apply (u ?_).trans
  · simp only [true_and,minus,if_true]
  intro j hj
  obtain ⟨a,b⟩ := pair_lengths l hj
  rw [a,Stretch.left,Dissertation.B060.phi_zero]
  exact ⟨fun h => if_pos h,fun h => ⟨if_neg h,by_contra fun n => h (.inr n)⟩,b⟩


theorem gamma_pos (h : alpha x 0 ≠ 0) (j : Ordinal.{u}) : 0 < gamma x j := by
  have l : 0 < gamma x 0 := by simpa only [gamma,sum_succ,sum_zero,zero_add] using Ordinal.pos_iff_ne_zero.mpr h
  exact l.trans_le (sum_mono _ (succ_le_iff.mpr (succ_pos _)))

theorem multiplier {p : Ordinal.{u}} (h : 0 < p) :
    (omega0 ^ (p+1)) ^ omega0 = omega0 ^ (p*omega0) := by
  rw [← opow_mul]
  congr 1
  apply le_antisymm _ (mul_le_mul_right' (le_succ p) _)
  have l : p+1 ≤ p*(1+1) := by
    rw [mul_add,mul_one]
    exact add_le_add_left (one_le_iff_pos.mpr h) _
  exact (mul_le_mul_right' l omega0).trans_eq (by
    rw [mul_assoc,Ordinal.mul_omega0 (by norm_num) (by
      simpa only [one_add_one_eq_two] using nat_lt_omega0 (2 : ℕ))])

theorem epsilon (base : BaseRule.{u}) :
    omegaMap x = x ↔ alpha x 0 ≠ 0 ∧ ∀ i < pairs x,
      (alpha x i ≠ 0 → omega0 ^ alpha x i = alpha x i ∧ earlier x i < alpha x i) ∧
      ∃ r, beta x i = omega0 ^ ((if alpha x i = 0 then gamma x i else alpha x i)*omega0) * r := by
  by_cases hx : x = 0
  · subst x
    simp [Dissertation.CutReview.om_zero,(zero_padding (0 : Surreal.{u})
      (Dissertation.B045.phi_zero.le)).1]
  have ne : 0 < pairs x := by
    apply Ordinal.pos_iff_ne_zero.mpr
    intro e
    exact hx (length_eq_zero_iff.mp (by rw [length_sum,e,sum_zero]))
  rw [omega_test base hx]
  have normalize (i : Ordinal.{u})
      (p : alpha x i ≠ 0 → omega0 ^ alpha x i = alpha x i ∧ earlier x i < alpha x i)
      (prev : ∀ j < i, alpha x j ≠ 0 → gamma x j = alpha x j) :
      alpha x i ≠ 0 → gamma x i = alpha x i := by
    intro pos
    obtain ⟨e,l⟩ := p pos
    have b : ∀ t ≤ i, ordinalSum (alpha x) t ≤ earlier x i := by
      intro t le
      induction t using Ordinal.limitRecOn with
      | H₁ => rw [sum_zero]; exact Ordinal.zero_le _
      | H₂ t v =>
        have lt := succ_le_iff.mp le
        by_cases z : alpha x t = 0
        · rw [sum_succ,z,add_zero]; exact v lt.le
        exact (prev t lt z).trans_le
          (Ordinal.le_iSup (fun k : Set.Iio i => alpha x k) ⟨t,lt⟩)
      | H₃ t lim v =>
        rw [sum_limit _ _ lim]
        exact Ordinal.iSup_le fun k => v k k.property (k.property.le.trans le)
    rw [gamma,sum_succ]
    exact (congrArg (ordinalSum (alpha x) i + ·) e.symm).trans
      ((add_omega0_opow (((b i le_rfl).trans_lt l).trans_eq e.symm)).trans e)
  have eq (a : alpha x 0 ≠ 0)
      (p : ∀ i < pairs x, alpha x i ≠ 0 → omega0 ^ alpha x i = alpha x i ∧ earlier x i < alpha x i)
      (i) (l : i < pairs x) :
      (omega0 ^ (gamma x i + 1)) ^ omega0 =
        omega0 ^ ((if alpha x i = 0 then gamma x i else alpha x i)*omega0) := by
    rw [multiplier (gamma_pos a i)]
    split
    · rfl
    next h =>
      have u : alpha x i ≠ 0 → gamma x i = alpha x i := by
        clear h
        induction i using Ordinal.lt_wf.induction with
        | h i ih => exact normalize i (p i l) (fun j t => ih j t (t.trans l))
      rw [u h]
  constructor
  · intro h
    have a := ((h 0 ne).1 (.inl rfl)).2
    have z := ((Ordinal.zero_le _).trans_lt a).ne'
    have p := fun i l n => (h i l).1 (.inr n)
    refine ⟨z,fun i l => ⟨p i l,?_⟩⟩
    rw [← eq z p i l]
    exact (h i l).2
  rintro ⟨a,h⟩ i l
  refine ⟨fun t => (h i l).1 (t.elim (fun e => e.symm ▸ a) id),?_⟩
  rw [eq a (fun j g => (h j g).1) i l]
  exact (h i l).2

end Dissertation.Phase2.Signs.BlockCriterion
