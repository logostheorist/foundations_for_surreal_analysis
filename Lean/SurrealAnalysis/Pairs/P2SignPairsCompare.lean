import SurrealAnalysis.Trees.P2SignPairsSum

/-! Compare concatenations across an ordinal boundary. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Ordinal Order
variable {f g a b c d : Ordinal.{u} → Ordinal.{u}} {m n k : Ordinal.{u}}

theorem sum_agree (h : ∀ i < n, f i = g i) : ordinalSum f n = ordinalSum g n := by
  induction n using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ j ih =>
    rw [sum_succ, sum_succ, ih (fun i l => h i (l.trans (lt_succ _))),h _ (lt_succ _)]
  | H₃ j l ih =>
    rw [sum_limit _ _ l, sum_limit _ _ l]
    exact iSup_congr fun i => ih i i.property (fun t ht => h _ (ht.trans i.property))

theorem sum_mono (f : Ordinal.{u} → Ordinal.{u}) : Monotone (ordinalSum f) := by
  intro i j h
  induction j using Ordinal.limitRecOn with
  | H₁ => rw [(Ordinal.zero_le i).antisymm h]
  | H₂ j ih =>
    rcases h.eq_or_lt with e|l
    · exact e ▸ le_rfl
    rw [sum_succ]
    exact (ih (lt_succ_iff.mp l)).trans (Ordinal.le_add_right _ _)
  | H₃ j hj _ =>
    rcases h.eq_or_lt with e|l
    · exact e ▸ le_rfl
    rw [sum_limit _ _ hj]
    exact Ordinal.le_iSup (fun k : Set.Iio j => ordinalSum f k) ⟨i,l⟩

def offsets (a b : Ordinal.{u} → Ordinal.{u}) := ordinalSum (fun i => a i + b i)

theorem read_joinPairs (h : k < offsets a b n) :
    (word (joinPairs a b n)).plus k = true ↔
    ∃ i < n, offsets a b i ≤ k ∧ k < offsets a b i + a i := by
  classical
  let s : Sequence := ⟨offsets a b n,fun j =>
    decide (∃ i < n, offsets a b i ≤ j.val ∧ j.val < offsets a b i + a i)⟩
  change (word (realize s)).plus k = true ↔ _
  rw [realize_sign s k h]
  exact decide_eq_true_eq.to_iff

theorem compare_at_plus {x y : Surreal.{u}} (hy : length x < length y)
    (h : ∀ i < length x, (word x).plus i = (word y).plus i)
    (s : (word y).plus (length x) = true) : x < y := by
  refine Address.compare.mp ⟨length x,?_,?_⟩
  · intro i hi
    simp only [Word.sym, if_pos (show i < (word x).len from hi),
      if_pos (show i < (word y).len from hi.trans hy), h _ hi]
  rw [stop,Word.sym,if_pos (show length x < (word y).len from hy),s]
  decide

theorem compare_at_minus {x y : Surreal.{u}} (hy : length x < length y)
    (h : ∀ i < length x, (word x).plus i = (word y).plus i)
    (s : (word y).plus (length x) = false) : y < x := by
  refine Address.compare.mp ⟨length x,?_,?_⟩
  · intro i hi
    simp only [Word.sym, if_pos (show i < (word x).len from hi),
      if_pos (show i < (word y).len from hi.trans hy), h _ hi]
  rw [stop,Word.sym,if_pos (show length x < (word y).len from hy),s]
  decide

/-- Adding a pair with nonzero plus part strictly increases a concatenation,
including after an arbitrary limit number of existing pairs. -/
theorem join_lt (lt : m < n) (ha : ∀ i < m, a i = c i) (hb : ∀ i < m, b i = d i)
    (new : 0 < c m) : joinPairs a b m < joinPairs c d n := by
  have eq (i) (hi : i ≤ m) : offsets a b i = offsets c d i :=
    sum_agree fun j l => by rw [ha _ (l.trans_le hi),hb _ (l.trans_le hi)]
  have e : length (joinPairs a b m) = offsets c d m := (length_joinPairs _ _ _).trans (eq _ le_rfl)
  have u : offsets c d m < offsets c d n := by
    apply lt_of_lt_of_le _ (sum_mono (fun i => c i + d i) (succ_le_iff.mpr lt))
    rw [sum_succ]
    exact lt_add_of_pos_right _ (new.trans_le (Ordinal.le_add_right _ _))
  refine compare_at_plus (e.trans_lt (u.trans_eq (length_joinPairs _ _ _).symm)) ?_ ?_
  · intro i hi
    have l := hi.trans_eq e
    rw [Bool.eq_iff_iff, read_joinPairs (hi.trans_eq (length_joinPairs _ _ _)),
      read_joinPairs (l.trans u)]
    constructor
    · rintro ⟨j,hj,p,q⟩
      rw [eq _ hj.le] at p q
      rw [ha _ hj] at q
      exact ⟨j,hj.trans lt,p,q⟩
    · rintro ⟨j,_,p,q⟩
      have hj : j < m := lt_of_not_ge fun ge =>
        l.not_le ((sum_mono (fun i => c i + d i) ge).trans p)
      rw [← eq _ hj.le] at p q
      rw [← ha _ hj] at q
      exact ⟨j,hj,p,q⟩
  · rw [e, read_joinPairs u]
    exact ⟨m,lt,le_rfl,lt_add_of_pos_right _ new⟩

end Dissertation.Phase2.Signs
