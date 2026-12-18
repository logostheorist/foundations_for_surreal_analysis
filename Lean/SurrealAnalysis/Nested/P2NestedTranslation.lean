import SurrealAnalysis.Nested.P2TermRank

/-! Translation by a common higher part preserves and reflects the
numerical levels. Source: nested truncation, Fact 2(1). -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested Dissertation.GeneralRank
open Scale (coeff active)
open Selectors (Before)
open scoped Classical
variable {x y z : Surreal.{u}} {e d : Scale.{u}} {r : ℝ} {L : Scale.{u} → Surreal.{u}}

theorem Higher.off (h : Higher z e) (l : d.val ≤ e.val) : coeff z d = 0 :=
  not_ne_iff.mp fun n => (h d (d.nonzero_iff.mp n)).not_le l

theorem Higher.weak (h : Higher z e) : e.weak.trunc z = z := by
  apply Scale.coeff_injective
  funext f
  rw [Scale.weak_coeff]
  split
  · rfl
  next k => exact (h.off (le_of_not_gt k)).symm

theorem Higher.strict (h : Higher z e) : e.strict.trunc z = z := by
  rw [segment,h.weak,h.off le_rfl,map_zero,mul_zero,add_zero]

theorem Higher.coeff_sum (h : Higher z e) (x : Surreal.{u}) :
    coeff (z+x) e = coeff x e := by
  rw [Scale.coeff_add,Pi.add_apply,h.off le_rfl,zero_add]

theorem before_at (h : Before z x) (a : e ∈ active x) : Higher z e :=
  fun d hd => h d hd e a

theorem disjoint_at (h : Before z x) (a : e ∈ active z) :
    ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = 0 :=
  fun d l => not_ne_iff.mp fun n => (h _ a _ (d.nonzero_iff.mp n)).not_le l

theorem union_at (h : Before z x) : e ∈ active (z+x) ↔ e ∈ active z ∨ e ∈ active x := by
  constructor
  · intro u
    by_cases g : e ∈ active z
    · exact Or.inl g
    apply Or.inr
    have v := e.nonzero_iff.mpr u
    have w := not_ne_iff.mp (mt e.nonzero_iff.mp g)
    rw [Scale.coeff_add,Pi.add_apply,w,zero_add] at v
    exact e.nonzero_iff.mp v
  · rintro (b|b)
    · apply e.nonzero_iff.mp
      rw [Scale.coeff_add,Pi.add_apply,disjoint_at h b e le_rfl,add_zero]
      exact e.nonzero_iff.mpr b
    · apply e.nonzero_iff.mp
      rw [(before_at h b).coeff_sum]
      exact e.nonzero_iff.mpr b

theorem add_trunc (a : Before z x) (b : Before z y) :
    Truncation x y ↔ Truncation (z+x) (z+y) := by
  rw [agreement,agreement]
  constructor
  · intro h e u d l
    rw [Scale.coeff_add,Scale.coeff_add,Pi.add_apply,Pi.add_apply]
    rcases (union_at a).mp u with u|u
    · rw [disjoint_at a u d l,disjoint_at b u d l]
    · rw [h e u d l]
  · intro h e u d l
    have k := h e ((union_at a).mpr (Or.inr u)) d l
    rw [Scale.coeff_add,Scale.coeff_add,Pi.add_apply,Pi.add_apply] at k
    exact add_left_cancel k

theorem add_pivot (a : Higher z d) (b : Higher z e) :
    Pivot x y d e r ↔ Pivot (z+x) (z+y) d e r := by
  simp only [Pivot,Ball.trunc_add,a.weak,b.weak,a.strict,a.coeff_sum,b.coeff_sum,add_right_inj]

theorem pivot_sites (a : Before z x) (b : Before z y) (nx : x ≠ 0)
    (h : Pivot (z+x) (z+y) d e r) (nr : r ≠ 0) : Higher z d ∧ Higher z e := by
  obtain ⟨t,g,v,u⟩ := h
  have l : d ∈ active (z+x) := d.nonzero_iff.mp (by rw [g];exact sign_ne _)
  have m : e ∈ active (z+y) := e.nonzero_iff.mp (by rwa [u])
  have p : Higher z d := by
    rcases (union_at a).mp l with q|q
    · obtain ⟨k,hk⟩ := Scale.separation nx
      have r := a _ q _ hk
      have j := Scale.strict_coeff (z+x) d k
      rw [v,if_neg r.not_le] at j
      exact ((k.nonzero_iff.mpr ((union_at a).mpr (Or.inr hk))) j).elim
    exact before_at a q
  refine ⟨p,?_⟩
  rcases (union_at b).mp m with q|q
  · have j := Scale.weak_coeff (z+x) d e
    rw [t,Scale.weak_coeff,if_neg (lt_irrefl _),if_pos (p e q)] at j
    exact ((e.nonzero_iff.mpr ((union_at a).mpr (Or.inl q))) j.symm).elim
  exact before_at b q

theorem translation_level (a : Before z x) (b : Before z y) (nx : x ≠ 0) (n : ℕ) :
    level L n x y ↔ level L n (z+x) (z+y) := by
  cases n with
  | zero => exact add_trunc a b
  | succ n =>
    constructor
    · rintro ⟨d,e,r,u,v,ne,w,g⟩
      have k := pivot_iff.mpr w
      have dx : d ∈ active x := d.nonzero_iff.mp (by rw [k.2.1];exact sign_ne _)
      have ey : e ∈ active y := e.nonzero_iff.mp (by rwa [k.2.2.2])
      exact ⟨d,e,r,u,v,ne,pivot_iff.mp ((add_pivot (before_at a dx) (before_at b ey)).mp k),g⟩
    · rintro ⟨d,e,r,u,v,ne,w,g⟩
      have k := pivot_iff.mpr w
      have t := pivot_sites a b nx k ne
      exact ⟨d,e,r,u,v,ne,pivot_iff.mp ((add_pivot t.1 t.2).mpr k),g⟩

theorem translation (a : Before z x) (b : Before z y) (nx : x ≠ 0) :
    related L x y ↔ related L (z+x) (z+y) :=
  exists_congr fun i => translation_level a b nx i

theorem exp_translation {E : Surreal.{u} → Surreal.{u}} (p : ExpData E)
    (a : Before z x) (b : Before z y) (nx : x ≠ 0) :
    expRelated E x y ↔ expRelated E (x+z) (y+z) := by
  rw [exp_eq p,add_comm x,add_comm y]
  exact translation a b nx

end Dissertation.Phase2.Truncations
