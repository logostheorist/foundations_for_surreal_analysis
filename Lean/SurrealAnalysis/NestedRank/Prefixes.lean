import SurrealAnalysis.NestedRank.Obstructions

/-! A sufficient rank criterion and its normalized-monomial instance.
No assumption of transitivity is made. -/
noncomputable section
universe u
namespace Dissertation.GeneralRank
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B060 (length)
open Dissertation.Selectors (Ordinary)
open scoped Classical

variable {R : Surreal.{u} → Surreal.{u} → Prop} {x y : Surreal.{u}}

def Strict (R : Surreal.{u} → Surreal.{u} → Prop) (x y : Surreal.{u}) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ R x y ∧ x ≠ y

def RespectsPrefixes (R : Surreal.{u} → Surreal.{u} → Prop) :=
  ∀ ⦃x y⦄, Strict R x y → (word x).Prefix (word y)

theorem earlier (h : RespectsPrefixes R) (r : Strict R x y) : length x < length y := by
  have p := h r
  refine lt_of_le_of_ne p.1 (fun e => r.2.2.2 ?_)
  exact prefix_unique p ⟨le_rfl,fun _ _ => rfl⟩ e

theorem wf_prefix (h : RespectsPrefixes R) : WellFounded (Strict R) :=
  (InvImage.wf length Ordinal.lt_wf).mono (fun _ _ r => earlier h r)

theorem small_prefix (h : RespectsPrefixes R) (y : Surreal.{u}) :
    Small.{u} {x // Strict R x y} := by
  let code : {x // Strict R x y} → (length y).toType :=
    fun t => enumIsoToType _ ⟨length t.1,earlier h t.2⟩
  apply small_of_injective (f := code)
  intro s t e
  exact Subtype.ext (prefix_unique (h s.2) (h t.2)
    (congrArg Subtype.val ((enumIsoToType _).injective e)))

theorem prefix_rank (h : RespectsPrefixes R) :
    ∃! f : Surreal.{u} → Ordinal.{u}, IsRank (Strict R) f := by
  letI := small_prefix h
  exact rank_iff.mpr (wf_prefix h)

theorem at_zero {f : Surreal.{u} → Ordinal.{u}} (s : IsRank (Strict R) f) :
    f 0 = 0 := rank_zero s (fun _ r => r.2.1 rfl)

theorem birthday_bound (h : RespectsPrefixes R) {f : Surreal.{u} → Ordinal.{u}}
    (s : IsRank (Strict R) f) (x : Surreal.{u}) : f x ≤ length x := by
  induction x using (wf_prefix h).induction with
  | h x ih => exact (s x _).mpr (fun y r => (ih y r).trans_lt (earlier h r))

theorem ordinary_prefix (cut : Ordinary x y) : (word x).Prefix (word y) := by
  obtain ⟨e,cut⟩ := cut
  have eq : x = e.weak.trunc y :=
    coeff_injective (funext fun d => (cut d).trans (weak_coeff y e d).symm)
  rw [eq]
  exact e.weak.trunc_prefix y

/-- Retain the terms strictly above an active scale and replace the
coefficient at that scale by its sign, deleting everything below it. -/
theorem normalized_prefix {e : Scale.{u}} (h : e ∈ active y) :
    (word (point y e e)).Prefix (word y) := by
  apply chain_prefix _ (signed_prefix y e)
  have a : e.weak.Simple (head y e) := e.weak.simple y
  have b := size_of_term y e
  have c := term_dom h
  unfold point orient
  split
  next pos => exact (translated _ a a b).mpr (e.simplest pos b c)
  next neg =>
    have neg' : term y e < 0 := (le_of_not_gt neg).lt_of_ne h
    have b' : Dom (-(term y e)) e.val := by simpa [Dom] using b
    have c' : Dom e.val (-(term y e)) := by simpa [Dom] using c
    have t := (translated _ (e.weak.simple_neg a) (e.weak.simple_neg a) b').mpr
      (e.simplest (neg_pos.mpr neg') b' c')
    simpa only [neg_add_rev,neg_neg,add_comm] using reverse_prefix t

def Covered (x y : Surreal.{u}) : Prop :=
  Ordinary x y ∨ ∃ e ∈ active y, x = point y e e

theorem covered_prefix (c : Covered x y) : (word x).Prefix (word y) := by
  rcases c with cut | ⟨e,he,rfl⟩
  · exact ordinary_prefix cut
  · exact normalized_prefix he

theorem covered_rank (c : ∀ ⦃x y⦄, Strict R x y → Covered x y) :
    ∃! f : Surreal.{u} → Ordinal.{u}, IsRank (Strict R) f :=
  prefix_rank (fun _ _ r => covered_prefix (c r))

end Dissertation.GeneralRank
