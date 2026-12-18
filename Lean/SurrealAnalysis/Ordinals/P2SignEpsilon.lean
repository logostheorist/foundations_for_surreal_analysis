import SurrealAnalysis.Hierarchy.P2SignSurjective

/-! Identification with the positive-iterate epsilon cut in §6.1.
The constant options start at the first positive iterate of one. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

abbrev E := Phi.{u} 1

def epsilonSides (A : Sides.{u}) : Sides.{u} :=
  ⟨{v | (∃ n : ℕ, v = omegaMap^[n+1] 1) ∨
      ∃ n : ℕ, ∃ x ∈ A.L, v = omegaMap^[n+1] (E x + 1)},
    {v | ∃ n : ℕ, ∃ x ∈ A.R, v = omegaMap^[n+1] (E x - 1)}⟩

theorem epsilon_fixed (x : Surreal.{u}) : omegaMap (E x) = E x :=
  canonical_hierarchy.om zero_lt_one x

theorem one_lt_E (x : Surreal.{u}) : 1 < E x :=
  om_zero.symm.trans_lt ((om_strict (fixed_pos (epsilon_fixed x))).trans_eq (epsilon_fixed x))

theorem epsilon_bounds (x : Surreal.{u}) :
    E x + 1 < 2 * E x ∧ 2 * E x < omegaMap (E x + 1) ∧
    omegaMap (E x - 1) < E x / 2 ∧ E x / 2 < E x - 1 := by
  have a := one_lt_E x
  have b : E x < E x + 1 := lt_add_of_pos_right _ zero_lt_one
  have c : E x - 1 < E x := sub_lt_self _ zero_lt_one
  have p : Power (E x) := ⟨_,epsilon_fixed x⟩
  have t : (2 : Surreal.{u}) < E x := by
    simpa only [mul_one] using Power.twice ⟨_,om_zero⟩ p a
  exact ⟨by linarith,p.twice ⟨_,rfl⟩ ((epsilon_fixed x).symm.trans_lt (om_strict b)),
    Power.half ⟨_,rfl⟩ p ((om_strict c).trans_eq (epsilon_fixed x)),by
      rw [div_lt_iff₀ (by norm_num : (0 : Surreal.{u}) < 2)]
      linarith⟩

theorem word_iterate (v : List (Idx (1 : Ordinal.{u}))) :
    word (earlier Phi 1) v = omegaMap^[v.length] := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [word,ih,List.length_cons,Function.iterate_succ',earlier,
      lt_one_iff_zero.mp (atIndex i).property,phi_base]

theorem epsilon_presented {A : Sides.{u}} {x : Surreal.{u}} (p : Presents A x) :
    Presents (epsilonSides A) (E x) := by
  have k := canonical_hierarchy.{u}
  have fixed (n : ℕ) : omegaMap^[n] (E x) = E x := Function.iterate_fixed (epsilon_fixed x) n
  have m := k.strict 1
  apply cofinal_value (k.presents zero_lt_one p)
  · constructor
    · rintro _ ⟨v,z,h,rfl⟩
      rw [word_iterate]
      rcases h with rfl|⟨t,l,rfl⟩
      · refine ⟨_,.inl ⟨v.length,rfl⟩,?_⟩
        rw [Function.iterate_succ_apply]
        exact (om_strict.iterate _).monotone (Cuesta.omega_pos _).le
      refine ⟨_,.inr ⟨v.length,t,l,rfl⟩,?_⟩
      rw [Function.iterate_succ_apply]
      exact (om_strict.iterate _).monotone (epsilon_bounds _).2.1.le
    rintro _ ⟨v,z,⟨t,l,rfl⟩,rfl⟩
    rw [word_iterate]
    refine ⟨_,⟨v.length,t,l,rfl⟩,?_⟩
    rw [Function.iterate_succ_apply]
    exact (om_strict.iterate _).monotone (epsilon_bounds _).2.2.1.le
  constructor
  · rintro _ (⟨n,rfl⟩|⟨n,t,l,rfl⟩)
    · exact ((om_strict.iterate _) (one_lt_E _)).trans_eq (fixed _)
    have h := twice_lt (epsilon_fixed t) (epsilon_fixed x) (m (p.1.1 t l))
    exact ((om_strict.iterate _) ((epsilon_bounds t).1.trans h)).trans_eq (fixed _)
  rintro _ ⟨n,t,l,rfl⟩
  have h := lt_half (epsilon_fixed x) (epsilon_fixed t) (m (p.1.2 t l))
  exact (fixed _).symm.trans_lt ((om_strict.iterate _) (h.trans (epsilon_bounds t).2.2.2))

theorem epsilon_profile : PVR E.{u} H = 0 ∧ PVR E.{u} 0 = 1 :=
  Ranks.epsilon_profile (canonical_hierarchy.bound 1) (canonical_hierarchy.agrees 1)

end Dissertation.Phase2.Signs.Veblen
