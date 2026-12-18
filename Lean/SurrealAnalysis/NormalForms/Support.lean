import SurrealAnalysis.NormalForms.Scan

/-! Support in decreasing order of Archimedean scales. A Scan gives an
explicit ordinal enumeration, including insertion cuts for absent keys.
We keep exactly the first terminal mark of each active scale. -/
noncomputable section
universe u v w
namespace Dissertation.B047
open Dissertation.B045 Ordinal
open scoped NaturalOps

section Restrict
variable {K : Type v} {E : Type w} {r : K → K → Prop} {s : E → E → Prop}
  {A : Set K} {B : Set E} (t : Scan.{u} r A) (f : E → K)

def tape : Word.{u} := ⟨t.size, fun _ => false⟩
def selected (B : Set E) (i : Ordinal.{u}) := ∃ e ∈ B, t.before (f e) = i

def restrictScan (mem : ∀ e ∈ B, f e ∈ A)
    (ord : ∀ e d, r (f e) (f d) ↔ s e d) : Scan.{u} s B where
  size := (tape t).rank (selected t f B) t.size
  before e := (tape t).rank (selected t f B) (t.before (f e))
  bound e := (tape t).rank_mono _ (t.bound _)
  mono e d h := (tape t).rank_mono _ (t.mono _ _ ((ord e d).mpr h))
  step e d he h := Word.rank_strict ⟨e,he,rfl⟩ (t.step _ _ (mem e he) ((ord e d).mpr h))
  inside e he := Word.rank_strict ⟨e,he,rfl⟩ (t.inside _ (mem e he))
  ordered e he d hd h := (ord e d).mp (t.ordered _ (mem e he) _ (mem d hd)
    (lt_of_not_ge fun l => (not_le_of_gt h) ((tape t).rank_mono _ l)))
  full i hi := by
    have l := ((tape t).rank_iff _ _ _).mp hi
    obtain ⟨e,he,p⟩ := (tape t).member _ _ l
    refine ⟨e,he,?_⟩
    dsimp only
    rw [p]
    exact ((tape t).increasing _).injective ((tape t).at_rank _ ((tape t).member _ _))

theorem restrict_le (mem : ∀ e ∈ B, f e ∈ A)
    (ord : ∀ e d, r (f e) (f d) ↔ s e d) :
    (restrictScan t f mem ord).size ≤ t.size :=
  csInf_le' (show t.size ≤ (tape t).atPos (selected t f B) t.size from
    le_enumOrd_self ((tape t).unbounded _))
end Restrict

def earlier (e d : Scale.{u}) := d.val < e.val
def terminalKey (e : Scale.{u}) : Scale.Mark.{u} := .term e 0

theorem terminal_order (e d : Scale.{u}) :
    Scale.prior (terminalKey e) (terminalKey d) ↔ earlier e d := by
  change (d.val < e.val ∨ e = d ∧ (0 : Ordinal.{u}) < 0) ↔ d.val < e.val
  simp

theorem terminal_mem (x : Surreal.{u}) (e : Scale.{u}) (h : e ∈ Scale.active x) :
    terminalKey e ∈ keys Scale.pref (supp dyadic (Scale.coeff x)) :=
  ⟨e.nonzero_iff.mpr h, Or.inl rfl⟩

def supportScan (x : Surreal.{u}) : Scan.{u} earlier (Scale.active x) :=
  restrictScan (Scale.scan x) terminalKey (terminal_mem x) terminal_order

def nu (x : Surreal.{u}) := (supportScan x).size

theorem nu_le_size (x : Surreal.{u}) : nu x ≤ Scale.size x :=
  restrict_le (Scale.scan x) terminalKey (terminal_mem x) terminal_order

theorem nu_zero_iff (x : Surreal.{u}) : nu x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨e,he,_⟩ := Scale.first_nonzero ne
    exact (not_lt_of_ge (Ordinal.zero_le _)) (((supportScan x).inside e
      (e.nonzero_iff.mp he)).trans_eq h)
  rintro rfl
  apply le_antisymm _ (Ordinal.zero_le _)
  apply le_of_not_gt
  intro h
  obtain ⟨e,he,_⟩ := (supportScan (0 : Surreal.{u})).full 0 h
  apply e.nonzero_iff.mpr he
  have g := congrFun (Scale.coeff_add 0 0) e
  rw [zero_add,Pi.add_apply] at g
  linarith

theorem active_add (x y : Surreal.{u}) :
    Scale.active (x+y) ⊆ Scale.active x ∪ Scale.active y := by
  intro e h
  rw [← Scale.nonzero_iff, Scale.coeff_add, Pi.add_apply] at h
  rw [Set.mem_union, ← Scale.nonzero_iff, ← Scale.nonzero_iff]
  exact or_iff_not_imp_left.mpr fun hx hy => h (by rw [not_ne_iff.mp hx,hy,zero_add])

/-- Theorem 33. The merge inequality needs no disjointness assumption. -/
theorem nu_add (x y : Surreal.{u}) : nu (x+y) ≤ nu x ♯ nu y :=
  (supportScan x).merge (supportScan y) (supportScan (x+y)) (active_add x y)

end Dissertation.B047
