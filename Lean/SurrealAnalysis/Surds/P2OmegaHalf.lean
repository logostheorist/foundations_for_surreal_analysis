import SurrealAnalysis.Surds.P2Surds
import SurrealAnalysis.Pairs.P2SupportExamples
import SurrealAnalysis.Runs.P2SignReal

/-! §4.2. Two elementary length tests at the first infinite ordinal.
All inequalities and reciprocals are in the actual field. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B045.Address Dissertation.B049 Dissertation.SurdReview
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Facts
open Dissertation.B060 (length length_neg length_ordinal length_add_le le_length leading rho)
open Ordinal _root_.Order
open scoped NaturalOps Dissertation.Phase2.Cuesta
local notation "W" => Ordinal.toSurreal omega0

theorem omega_one : omegaMap (1:Surreal.{u}) = W := by
  rw [← emb_unit,Passing.omega_ordinal,opow_one]

theorem omega_reciprocal :
    length (W : Surreal.{u}) = omega0 ∧ length (W : Surreal.{u})⁻¹ = omega0 ∧
    rho ((W : Surreal.{u}) * (W : Surreal.{u})⁻¹) = 1 ∧ rho ((W : Surreal.{u}) * (W : Surreal.{u})⁻¹) < rho (W : Surreal.{u}) ⨳ rho (W : Surreal.{u})⁻¹ ∧
    rho (W : Surreal.{u}) ⨳ rho (W : Surreal.{u})⁻¹ = omega0 ^ (2:Ordinal.{u}) := by
  have p : 0 < (W : Surreal.{u}) := emb_zero.symm.trans_lt (toSurreal.strictMono omega0_pos)
  have h : length (W : Surreal.{u})⁻¹ = omega0 := by
    rw [← omega_one,← omega_neg]
    apply le_antisymm _ (scale_infinite (neg_ne_zero.mpr one_ne_zero))
    simpa only [length_neg,length_one,opow_one] using omega_upper (-(1:Surreal.{u}))
  have g : leading (omega0:Ordinal.{u}) = omega0 := by simpa using leading_power (1:Ordinal.{u})
  have t : omega0 ⨳ omega0 = omega0 ^ (2:Ordinal.{u}) := by
    simpa [nadd_one] using natural_powers (1:Ordinal.{u}) 1
  rw [mul_inv_cancel₀ p.ne',rho,rho,rho,length_one,length_ordinal,h,g,t,
    finite_surd zero_lt_one one_lt_omega0]
  exact ⟨rfl,rfl,rfl,by simpa only [opow_zero] using (opow_lt_opow_iff_right one_lt_omega0).mpr (by norm_num : (0:Ordinal.{u}) < 2),rfl⟩

def InfiniteAbove (y : Surreal.{u}) := ∀ n : ℕ, (n:Surreal.{u}) < y

theorem minus_tail (n : ℕ) :
    length ((W : Surreal.{u}) - n) = omega0 + n ∧
    ∀ y : Surreal.{u}, InfiniteAbove y → y ≤ (W : Surreal.{u}) - n →
      (word ((W : Surreal.{u}) - n)).Prefix (word y) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,_root_.sub_zero,add_zero,length_ordinal,true_and]
    intro y g l
    apply min_prefix (.inr (show Minimal y W W from ⟨l,le_rfl,?_⟩))
    intro t a _
    rw [length_ordinal]
    by_contra! b
    obtain ⟨n,k⟩ := lt_omega0.mp b
    have v := le_length t
    rw [k,Passing.cast] at v
    exact (g n).not_le (a.trans v)
  | succ n ih =>
    have u : InfiniteAbove ((W : Surreal.{u}) - (n+1 : ℕ)) := by
      intro m
      rw [lt_sub_iff_add_lt,← Nat.cast_add]
      exact CutReview.finite_lt _
    have v : (W : Surreal.{u}) - (n+1 : ℕ) < (W : Surreal.{u}) - n := sub_lt_sub_left (by exact_mod_cast Nat.lt_succ_self n) _
    have low (t : Surreal.{u}) (p : InfiniteAbove t) (l : t < (W : Surreal.{u}) - n) :
        succ (omega0 + (n:Ordinal.{u})) ≤ length t := by
      have q := ih.2 t p l.le
      rw [← ih.1]
      exact succ_le_of_lt (lt_of_le_of_ne q.1
        (fun eq => l.ne (prefix_unique q ⟨le_rfl,fun _ _ => rfl⟩ eq).symm))
    have r : length ((W : Surreal.{u}) - (n+1 : ℕ)) = omega0 + ((n+1:ℕ):Ordinal.{u}) := by
      apply le_antisymm
      · rw [sub_eq_add_neg]
        exact (length_add_le _ _).trans_eq (by
          rw [length_ordinal,length_neg,(B046.nat_word _).1,nadd_nat])
      · rw [Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ]; exact low _ u v
    refine ⟨r,fun y p l => min_prefix (.inr ⟨l,le_rfl,?_⟩)⟩
    intro t a b
    rw [r,Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ]
    exact low _ (fun m => (p m).trans_le a) (b.trans_lt v)

theorem half_omega (n : ℕ) : (n:Surreal.{u}) < (W : Surreal.{u}) / 2 := by
  have k := CutReview.finite_lt.{u} (n+n)
  rw [Nat.cast_add] at k
  linarith

theorem omega_half_upper : length ((W : Surreal.{u}) / 2) ≤ omega0 + omega0 := by
  let l (i : ULift.{u} ℕ) := (i.down : Surreal.{u})
  let r (i : ULift.{u} ℕ) := (W : Surreal.{u}) - i.down
  refine birth_of_simplest l r _ (fun i j => ?_) ?_ _ (fun i => ?_) (fun i => ?_)
  · exact lt_sub_iff_add_lt.mpr (by unfold l;rw [← Nat.cast_add]; exact CutReview.finite_lt _)
  · intro t lo hi
    let b := min t ((W : Surreal.{u})-t)
    have bi : InfiniteAbove b := fun n => lt_min (lo ⟨n⟩) (lt_sub_comm.mpr (hi ⟨n⟩))
    have v : b ≤ t := min_le_left _ _
    have w : b ≤ (W : Surreal.{u}) - t := min_le_right _ _
    have p : 0 < b := by simpa using bi 0
    let d := (B047.onto (1 : Surreal.{u})).choose
    have a : d.val = (W : Surreal.{u}) := omega_one
    have e : d.part 1 = (W : Surreal.{u}) / 2 := by
      have h := d.double_part 0
      rw [Scale.part_zero,a] at h
      linarith
    have k : Minimal b (d.part 1 + d.part 1 - b) (d.part 1) := by
      by_cases g : Dom d.val b
      · exact Scale.trimmed p g (by rw [e];linarith)
      apply Scale.part_interval _ p g
      rw [a]
      have z := (minus_tail.{u} 0).2 b bi
      simp only [Nat.cast_zero,_root_.sub_zero] at z
      exact z (by linarith)
    rw [e] at k
    exact k.2.2 t v (by linarith)
  · exact (B046.nat_word _).1.trans_lt ((nat_lt_omega0 _).trans_le (Ordinal.le_add_right _ _))
  · exact (minus_tail _).1.trans_lt (add_lt_add_left (nat_lt_omega0 _) _)


theorem omega_half_word :
    let x := (W : Surreal.{u}) / 2
    length x = omega0 + omega0 ∧
    (∀ i < omega0, (word x).sym i = 2) ∧
    ∀ i < omega0, (word x).sym (omega0 + i) = 0 := by
  let x := (W : Surreal.{u}) / 2
  have p (n : ℕ) : x < W - n := by unfold x; linarith only [half_omega.{u} n]
  have g (n : ℕ) := (minus_tail.{u} n).2 x half_omega (p n).le
  refine ⟨omega_half_upper.antisymm ?_,?_,?_⟩
  · apply add_le_of_forall_add_lt omega0_pos
    intro i hi
    obtain ⟨n,rfl⟩ := lt_omega0.mp hi
    rw [← (minus_tail.{u} n).1]
    exact lt_of_le_of_ne (g n).1 (fun h =>
      (p n).ne (prefix_unique (g n) ⟨le_rfl,fun _ _ => rfl⟩ h).symm)
  · intro i hi
    obtain ⟨n,rfl⟩ := lt_omega0.mp hi
    exact Signs.below_ordinal_plus (by rw [Passing.cast];exact half_omega n)
  intro i hi
  obtain ⟨n,rfl⟩ := lt_omega0.mp hi
  rw [← (minus_tail.{u} n).1]
  exact hidden (g n) (p n)

end Dissertation.Phase2.Measures
