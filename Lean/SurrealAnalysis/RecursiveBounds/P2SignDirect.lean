import SurrealAnalysis.RecursiveBounds.P2SignOptions
import SurrealAnalysis.RecursiveBounds.SharpApplication

/-! The direct test uses only evaluated sets of values, without the
finite-derivation premise of B050.Options. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

open Dissertation.B025 (stage_small)

theorem evaluated_cut {A : Sides.{u}} {x : Surreal.{u}} {T : Ordinal.{u}}
    (p : Presents A x) (h : ∀ y ∈ A.L ∪ A.R, length y < T) : length x ≤ T := by
  letI : Small.{u} A.L := stage_small _ T (fun y hy => h y (.inl hy))
  letI : Small.{u} A.R := stage_small _ T (fun y hy => h y (.inr hy))
  let l := (equivShrink.{u} A.L).symm
  let r := (equivShrink.{u} A.R).symm
  apply birth_of_simplest (fun i => (l i).val) (fun j => (r j).val) x
    (fun i j => (p.1.1 _ (l i).property).trans (p.1.2 _ (r j).property)) _
    T (fun i => h _ (.inl (l i).property)) (fun j => h _ (.inr (r j).property))
  intro t a b
  apply p.2
  constructor
  · intro z hz
    obtain ⟨i,e⟩ := l.surjective ⟨z,hz⟩
    simpa only [e] using a i
  · intro z hz
    obtain ⟨j,e⟩ := r.surjective ⟨z,hz⟩
    simpa only [e] using b j

def Direct (s : Surreal.{u} → Sides.{u}) (m : Ordinal.{u}) :=
  ∀ d x, length x < eps d → ∀ y ∈ (s x).L ∪ (s x).R, rho y < phi (m+1) d

variable {f : Unary.{u}} {s : Surreal.{u} → Sides.{u}} {m : Ordinal.{u}}
variable (p : ∀ x, Presents (s x) (f x)) (h : Direct s m)

include p h

theorem weak_output (d : Ordinal.{u}) (x : Surreal.{u}) (hx : length x < eps d) :
    length (f x) ≤ phi (m+1) d :=
  evaluated_cut (p x) (fun y hy => length_lt_of_rho_lt (height_fixed _ _) (h d x hx y hy))

theorem direct_ranks : VR f ≤ BVR f ∧ BVR f ≤ ↑(m+1) := by
  refine ⟨(bridge f).1,(uniform_iff _ _).mpr ?_⟩
  intro g x hx
  have k := weak_output p h (succ (length x)) x
    ((lt_succ _).trans_le (phi_normal 1).le_apply)
  exact k.trans_lt (((phi_normal _).strictMono
    ((Facts.epsilon_limit (height_fixed _ _)).succ_lt hx)).trans_eq
      (phi_fixed (lt_succ (m+1)) g))

theorem direct_equality (eq : VR f = ↑(m+1)) :
    ∃ d x, length x < eps d ∧ d < phi (m+1) d ∧ length (f x) = phi (m+1) d ∧
      ∀ b < phi (m+1) d, ∃ y ∈ (s x).L ∪ (s x).R, b < rho y := by
  have bad : ¬ Bound f m := by
    rw [← vr_le_iff_bound,eq,WithTop.coe_le_coe]
    exact (lt_succ _).not_le
  unfold Bound PartialBound at bad
  push_neg at bad
  obtain ⟨d,x,hx,ge⟩ := bad
  have e := height_fixed m d
  have t := Facts.epsilon_limit e
  have eqx := (weak_output p h d x hx).antisymm (ge.trans (rho_le_length _))
  refine ⟨d,x,hx,?_,eqx,?_⟩
  · rcases ((phi_normal (m+1)).le_apply (a := d)).eq_or_lt with l|l
    · have s' : length x < phi (m+1) d :=
        hx.trans_le (phi_index_mono d (one_le_iff_pos.mpr (Ordinal.succ_pos m)))
      have a := weak_output p h (succ (length x)) x
        ((lt_succ _).trans_le (phi_normal 1).le_apply)
      exact False.elim (((phi_normal (m+1)).strictMono
        ((t.succ_lt s').trans_eq l.symm)).not_le (eqx.ge.trans a))
    exact l
  intro b hb
  by_contra! low
  have l := evaluated_cut (p x) (fun y hy =>
    below_power.mp ((low y hy).trans_lt (Facts.strict_power b)))
  exact ((isNormal_opow one_lt_omega0).strictMono (t.succ_lt hb)).not_le
    (e.trans_le (eqx.ge.trans l))

omit p h

theorem single_valued {I : Type u} (G : I → Unary.{u}) (g : ∀ i, VR (G i) ≤ ↑m)
    (list : ∀ x, (s x).L ∪ (s x).R ⊆ Set.range (fun i => G i x)) : Direct s m := by
  intro d x hx y hy
  obtain ⟨i,rfl⟩ := list x hy
  exact bound_of_vr_le (g i) d x hx

theorem sharp_ranks :
    VR Sharp.f.{u} = ↑((omega0+1)+1) ∧ BVR Sharp.f.{u} = ↑((omega0+1)+1) :=
  Sharp.sharp_both (Facts.fieldTrees _)

end Dissertation.Phase2.Signs.Ranks
