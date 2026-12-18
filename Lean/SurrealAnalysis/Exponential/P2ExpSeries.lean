import SurrealAnalysis.Exponential.P2SignHG
import SurrealAnalysis.NormalForms.P2Hahn
import SurrealAnalysis.Exponential.P2ExpOnto

/-! §6.3. Transport the entire Hahn series, including at limit lengths.
The identity for the recursive exponential is a separate proposition. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm.Series
open Signs.Growth Compounds.Exponential Dissertation.SurdReview
open scoped Dissertation.Phase2.Cuesta

def PureInput (s : Series.{u}) := ∀ i, 0 < s.exponent i

def pushG (s : Series.{u}) (p : s.PureInput) : Series.{u} where
  size := s.size
  exponent i := g (s.exponent i)
  scalar := s.scalar
  decreasing := fun _ j l => g_strict (p j) (s.decreasing l)
  nonzero := s.nonzero

def pushH (s : Series.{u}) : Series.{u} where
  size := s.size
  exponent i := h (s.exponent i)
  scalar := s.scalar
  decreasing := fun _ _ l => h_strict (s.decreasing l)
  nonzero := s.nonzero

theorem pureH (s : Series.{u}) : s.pushH.PureInput :=
  fun i => Dissertation.Inverse.h_positive h_canonical (s.exponent i)

theorem gh (s : Series.{u}) : s.pushH.pushG s.pureH = s := by
  simp only [pushG, pushH, left_inv]

theorem hg (s : Series.{u}) (p : s.PureInput) : (s.pushG p).pushH = s := by
  simp only [pushH, pushG, fun i => right_inv (s.exponent i) (p i)]

def transport : {s : Series.{u} // s.PureInput} ≃ Series.{u} where
  toFun s := s.val.pushG s.property
  invFun t := ⟨t.pushH,t.pureH⟩
  left_inv s := Subtype.ext (hg _ s.property)
  right_inv := gh

theorem transformed_support (s : Series.{u}) (p : s.PureInput) :
    support (s.pushG p).total = Set.range fun i => omegaMap (g (s.exponent i)) :=
  support_eq (s.pushG p).represents_total

theorem empty_exp (s : Series.{u}) (p : s.PureInput) (e : s.size = 0) :
    candidate s.total = omegaMap (s.pushG p).total := by
  have t : (s.pushG p).size = 0 := e
  rw [total, total, t, e, sum_zero, sum_zero, at_zero, Dissertation.CutReview.om_zero]

def ExpFormula : Prop := ∀ (s : Series.{u}) (p : s.PureInput),
  candidate s.total = omegaMap (s.pushG p).total

def LogFormula : Prop := ∀ s : Series.{u}, logValue (omegaMap s.total) = s.pushH.total

theorem exp_iff_log : ExpFormula.{u} ↔ LogFormula.{u} := by
  constructor
  · intro e s
    have a := e s.pushH s.pureH
    rw [gh] at a
    rw [← a, log_exp]
  · intro l s p
    have a := l (s.pushG p)
    rw [hg] at a
    rw [← a, exp_log onto (Cuesta.omega_pos _)]

def singleton (a : Surreal.{u}) : Series.{u} where
  size := 1
  exponent _ := a
  scalar _ := 1
  decreasing := by
    intro i j l
    exact ((Order.one_le_iff_pos.mpr ((Ordinal.zero_le i.val).trans_lt
      (show i.val < j.val from l))).not_lt j.property).elim
  nonzero _ := one_ne_zero

theorem singleton_total (a : Surreal.{u}) : (singleton a).total = omegaMap a := by
  let i : (singleton a).Ix := ⟨0,show (0 : Ordinal.{u}) < 1 from zero_lt_one⟩
  have t := (singleton a).sum_succ i
  change (singleton a).partialSum (Order.succ (0 : Ordinal)) =
    (singleton a).partialSum 0 + pure ((singleton a).scale i) 1 at t
  rw [sum_zero,zero_add,pure_one,index_value,Ordinal.succ_zero] at t
  exact t

theorem scale_of_formula (e : ExpFormula.{u}) (a : Surreal.{u}) (p : 0 < a) :
    candidate (omegaMap a) = omegaMap (omegaMap (g a)) := by
  have t := e (singleton a) (fun _ => p)
  change candidate (singleton a).total = omegaMap (singleton (g a)).total at t
  rwa [singleton_total,singleton_total] at t

theorem double_log (e : ∀ a : Surreal.{u}, 0 < a →
    candidate (omegaMap a) = omegaMap (omegaMap (g a))) (x : Surreal.{u}) :
    logValue (omegaMap (omegaMap x)) = omegaMap (h x) := by
  have t := e (h x) (Dissertation.Inverse.h_positive h_canonical x)
  rw [left_inv] at t
  rw [← t,log_exp]

theorem prefix_step (s : Series.{u}) (p : s.PureInput) (i : s.Ix)
    (add : ∀ a b : Surreal.{u}, candidate (a+b) = candidate a * candidate b)
    (term : candidate (omegaMap (s.exponent i) * Cuesta.real (s.scalar i)) =
      omegaMap (omegaMap (g (s.exponent i)) * Cuesta.real (s.scalar i)))
    (ih : candidate (s.partialSum i.val) = omegaMap ((s.pushG p).partialSum i.val)) :
    candidate (s.partialSum (Order.succ i.val)) =
      omegaMap ((s.pushG p).partialSum (Order.succ i.val)) := by
  rw [s.sum_succ i,(s.pushG p).sum_succ i,add,ih,Cuesta.omega_add,
    Cuesta.pure_eq,Cuesta.pure_eq,index_value,index_value,term]
  rfl

end Dissertation.Phase2.NormalForm.Series
