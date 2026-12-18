import SurrealAnalysis.NestedRank.Obstructions
import SurrealAnalysis.Passing.Passing

/-! Unbounded birthdays in a single predecessor fiber. -/
noncomputable section
universe u
namespace Dissertation.GeneralRank
open Ordinal Dissertation.Selectors Dissertation.B045 Dissertation.B045.Scale
open Dissertation.B047 Dissertation.B060 Dissertation.B049
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open scoped Classical
local notation "ι" => Ordinal.toSurreal

def gate (x : Surreal.{u}) :=
  1 + (x - 1) * (step (x - omegaMap x) * step (omegaMap x - x))

theorem gate_admitted (om : Admitted (fun x : Inputs.{u} 1 => omegaMap (x 0))) :
    Admitted (fun x : Inputs.{u} 1 => gate (x 0)) := by
  obtain ⟨e⟩ := om
  obtain ⟨s⟩ := step_admitted.{u}
  exact ⟨.add (.literal 1) (.mul (.sub (.coord 0) (.literal 1))
    (.mul (.comp (a := fun _ x => x 0 - omegaMap (x 0)) s (fun _ => .sub (.coord 0) e))
      (.comp (a := fun _ x => omegaMap (x 0) - x 0) s (fun _ => .sub e (.coord 0)))))⟩

theorem gate_eval (x : Surreal.{u}) : gate x = if omegaMap x = x then x else 1 := by
  unfold gate step
  rcases lt_trichotomy (omegaMap x) x with l | e | l
  · simp [l.ne,sub_neg.mpr l]
  · simp [e]
  · simp [l.ne',sub_neg.mpr l]

theorem inner_above {e : Surreal.{u}} (l : 1 < e) :
    Pure (omegaMap e) ∧ Pure (omegaMap e + omegaMap 1) ∧
    Ordinary (omegaMap e) (omegaMap e + omegaMap 1) := by
  have p := Dissertation.Passing.om_pos e
  have q := Dissertation.Passing.om_pos (1 : Surreal.{u})
  refine ⟨⟨p.ne',?_⟩,⟨(add_pos p q).ne',?_⟩,?_⟩
  · intro d hd
    have h := d.nonzero_iff.mpr hd
    rw [mono_coeff] at h
    split at h
    next eq => exact eq ▸ zero_lt_one.trans l
    next => exact (h rfl).elim
  · intro d hd
    have h := d.nonzero_iff.mpr hd
    rw [coeff_add,Pi.add_apply,mono_coeff,mono_coeff] at h
    by_contra! le
    simp [if_neg (le.trans_lt (zero_lt_one.trans l)).ne',if_neg (le.trans_lt zero_lt_one).ne'] at h
  · obtain ⟨c,hc⟩ := onto (1 : Surreal.{u})
    refine ⟨c,fun d => ?_⟩
    simp only [coeff_add,Pi.add_apply,mono_coeff,← power_lt,hc]
    by_cases h : 1 < power d
    · rw [if_pos h,if_neg h.ne,add_zero]
    · rw [if_neg h,if_neg (show e ≠ power d from fun eq => h (l.trans_eq eq))]

theorem epsilon_edge (i : Ordinal.{u}) : Edge gate (ι (eps i)) 1 := by
  let E := ι (eps i)
  have high : (1 : Surreal.{u}) < E := by
    rw [← emb_unit]
    exact toSurreal.strictMono (one_lt_phi zero_lt_one i)
  have p : 0 < E := zero_lt_one.trans high
  have q := Dissertation.Passing.om_pos (1 : Surreal.{u})
  have fix : omegaMap E = E := by
    unfold E
    rw [Dissertation.Passing.omega_ordinal,eps_omega_fixed]
  have inr := inner_above high
  rw [fix] at inr
  have h : E < E + omegaMap 1 := lt_add_of_pos_right _ q
  have nf : omegaMap (E + omegaMap 1) ≠ E + omegaMap 1 := by
    intro eq
    have bad := Dissertation.Passing.step h
    rw [eq,fix] at bad
    apply bad
    have le : omegaMap 1 ≤ E := by
      rw [← fix]
      apply le_of_lt
      exact power_lt.mp (by rwa [(onto _).choose_spec,(onto _).choose_spec])
    refine ⟨2,?_⟩
    rw [abs_of_pos (add_pos p q),abs_of_pos p,Nat.cast_ofNat,two_mul]
    exact add_le_add_left le _
  refine ⟨p.ne',one_ne_zero,high.ne',E,E + omegaMap 1,1,inr.1,inr.2.1,inr.2.2,h.ne,
    .inl rfl,zero_lt_one,?_,?_,?_,?_,?_⟩
  · change E = 0 + 1 * gate E
    rw [gate_eval,if_pos fix,zero_add,one_mul]
  · rw [gate_eval,if_neg nf,zero_add,one_mul,add_zero]
  all_goals simp [Before,empty_support]

theorem unbounded {R : Surreal.{u} → Surreal.{u} → Prop}
    (incl : ∀ x y, Edge gate x y → R x y) (a : Ordinal.{u}) :
    ∃ x, R x 1 ∧ a < length x := by
  refine ⟨_,incl _ _ (epsilon_edge (Order.succ a)),?_⟩
  rw [length_ordinal]
  exact (Order.lt_succ a).trans_le (phi_normal 1).strictMono.le_apply

theorem not_small {R : Surreal.{u} → Surreal.{u} → Prop}
    (incl : ∀ x y, Edge gate x y → R x y) :
    ¬ Small.{u} {x // R x 1} := by
  intro small
  let f : {x // R x 1} → Ordinal.{u} := fun x => length x.1
  obtain ⟨x,hx,l⟩ := unbounded incl (⨆ i, f i)
  exact l.not_le (Ordinal.le_iSup f ⟨x,hx⟩)

end Dissertation.GeneralRank
