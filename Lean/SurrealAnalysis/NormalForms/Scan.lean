import SurrealAnalysis.Pairs.KeyOrder

/-! Insertion cuts include absent keys, so the merger sees the same
order even when all early occurrences of a prefix cancel. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal Order
open Dissertation.B060 (length)
variable {x : Surreal.{u}} {a b : Mark.{u}} {i j : Ordinal.{u}}

def rank (x : Surreal.{u}) := (word x).rank (marked x)
def size (x : Surreal.{u}) := by
  classical
  exact if marked x (length x) then succ (rank x (length x)) else rank x (length x)

theorem size_inf (x : Surreal.{u}) :
    infPart (size x) = infPart (rank x (length x)) := by
  unfold size
  split
  · simpa only [Nat.cast_one] using inf_add_nat (rank x (length x)) 1
  · rfl

theorem placed.inside (p : placed x a i) : rank x i < size x := by
  obtain ⟨e,h⟩ := p
  have l := h.bounds.2.2.1.trans (e.strict.shorter x)
  have g : marked x i := ⟨a,e,h⟩
  unfold size
  rcases l.eq_or_lt with rfl|l
  · rw [if_pos g]; exact lt_succ _
  have t := Word.rank_strict (w := word x) g l
  split
  · exact t.trans (lt_succ _)
  · exact t

theorem rank_full (h : i < size x) : ∃ a j, placed x a j ∧ rank x j = i := by
  rcases lt_or_ge i (rank x (length x)) with l|l
  · have u := (word x).member (marked x) i (((word x).rank_iff _ _ _).mp l)
    obtain ⟨a,g⟩ := u
    exact ⟨a,_,g,((word x).increasing _).injective ((word x).at_rank _ (fun _ => ⟨a,g⟩))⟩
  unfold size at h
  split at h
  next g =>
    obtain ⟨a,p⟩ := g
    exact ⟨a,_,p,l.antisymm (lt_succ_iff.mp h)⟩
  next => exact ((not_lt_of_ge l) h).elim

def cutSet (x : Surreal.{u}) (a : Mark.{u}) :=
  {i | ∀ b j, placed x b j → prior b a → rank x j < i}

def insertion (x : Surreal.{u}) (a : Mark.{u}) := sInf (cutSet x a)

theorem cut_bound (x : Surreal.{u}) (a : Mark.{u}) : size x ∈ cutSet x a :=
  fun _ _ p _ => p.inside

theorem before_mem (x : Surreal.{u}) (a : Mark.{u}) : insertion x a ∈ cutSet x a :=
  csInf_mem ⟨_,cut_bound x a⟩

theorem placed.before_eq (p : placed x a i) : insertion x a = rank x i := by
  apply le_antisymm
  · apply csInf_le'
    intro b j g u
    exact Word.rank_strict (w := word x) (show marked x j from ⟨_,g⟩) ((g.order p).1.mpr u)
  · by_contra! u
    obtain ⟨b,j,g,r⟩ := rank_full (u.trans p.inside)
    have lt : j < i := lt_of_not_ge (fun k => (not_le_of_gt (r.trans_lt u))
      ((word x).rank_mono (marked x) k))
    exact (before_mem x a b j g ((g.order p).1.mp lt)).ne r

def scan (x : Surreal.{u}) : Scan.{u} prior (keys pref (supp dyadic (coeff x))) where
  size := size x
  before := insertion x
  bound a := csInf_le' (cut_bound x a)
  mono a b p := csInf_le' (show insertion x b ∈ cutSet x a from
    fun c j g q => before_mem x b c j g (q.trans p))
  step a b ha l := by
    obtain ⟨i,p⟩ := placed_iff.mpr ha
    rw [p.before_eq]; exact before_mem x b a i p l
  inside a ha := by
    obtain ⟨_,p⟩ := placed_iff.mpr ha
    rw [p.before_eq]; exact p.inside
  ordered a ha b hb t := by
    obtain ⟨i,p⟩ := placed_iff.mpr ha
    obtain ⟨j,q⟩ := placed_iff.mpr hb
    rw [p.before_eq,q.before_eq] at t
    exact (p.order q).1.mp (lt_of_not_ge (fun k => (not_le_of_gt t)
      ((word x).rank_mono (marked x) k)))
  full _ h := by
    obtain ⟨a,_,p,r⟩ := rank_full h
    exact ⟨a,placed_iff.mp ⟨_,p⟩,p.before_eq.trans r⟩

theorem size_add (x y : Surreal.{u}) : size (x+y) ≤ (size x).nadd (size y) := by
  apply (scan x).merge (scan y) (scan (x+y))
  rw [coeff_add]
  exact (collect_coefficients dyadic_zero (fun _ _ => dyadic_add) _ _).cover pref

end Dissertation.B045.Scale
