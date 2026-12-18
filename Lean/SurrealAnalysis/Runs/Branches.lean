import SurrealAnalysis.Runs.Exponent

/-! Branches of the tree of monomials. A minus of the exponent records
a larger ancestral monomial. This recasts Gonshor's two tests (p. 84)
as order tests on the actual support. -/
noncomputable section
universe u
namespace Dissertation.B045
open Ordinal Address
open Dissertation.B060 (length)

namespace Word
variable {a b c : Word.{u}} {i : Ordinal.{u}}

/-- A strict branch comparison against the terminal symbol. -/
def branch (a b : Word.{u}) (i : Ordinal.{u}) :=
  a.len = i ∧ ∀ k < i, a.sym k = b.sym k

theorem end_at (h : a.len = i) : a.sym i = 1 := by simp [sym,h]

theorem determined (ha : a.branch c i) (hb : b.branch c i) : ¬ a.Below b := by
  rintro ⟨j,_,g⟩
  rcases lt_or_ge j i with l|l
  · exact g.ne ((ha.2 _ l).trans (hb.2 _ l).symm)
  · simp [sym,ha.1,hb.1,not_lt.mpr l] at g

theorem sign_ne_end (h : i < a.len) : a.sym i ≠ 1 := by
  unfold sym
  rw [if_pos h]
  split <;> decide

theorem minus_lt (h : a.branch b i) (g : b.sym i = 0) : Below b a :=
  ⟨i,fun k hk => (h.2 k hk).symm, by rw [g,end_at h.1]; decide⟩

theorem lt_branch (h : a.branch b i) (g : Below b a) : b.sym i = 0 := by
  obtain ⟨j,hj,l⟩ := g
  rcases lt_trichotomy j i with t|rfl|t
  · exact (l.ne (h.2 _ t).symm).elim
  · rw [end_at h.1] at l
    omega
  · have e := hj _ t
    rw [end_at h.1] at e
    have r : ¬i < b.len := fun p => sign_ne_end p e
    simp [sym,h.1,not_lt.mpr t.le,not_lt.mpr ((le_of_not_gt r).trans t.le)] at l

theorem share_iff (h : a.branch b i) (g : b.sym i = 0) (l : Below b c) :
    Through b c i ↔ Below c a := by
  constructor
  · exact below_of_departure (fun j hj => (h.2 j hj).symm)
      (by rw [g,end_at h.1]; decide)
  intro t k hk
  have u : ∀ j < i, b.sym j = c.sym j := by
    intro j hj
    exact convex l t (fun m hm => (h.2 _ (hm.trans_lt hj)).symm) j le_rfl
  rcases hk.eq_or_lt with rfl|r
  · have aux : a.branch c k := ⟨h.1,fun j hj => (h.2 j hj).trans (u j hj)⟩
    exact g.trans (lt_branch aux t).symm
  exact u k r

end Word

namespace Scale
variable {e f d : Scale.{u}} {i : Ordinal.{u}}

theorem exponent_branch (h : Matches (word e.val) (length d.val) d.val)
    (l : length d.val ≤ length e.val) :
    d.exponent.branch e.exponent ((word e.val).rank e.atScale (length d.val)) := by
  have ha : ∀ j ≤ length d.val, j ∈ (word d.val).tape d.atScale ↔
      j ∈ (word e.val).tape e.atScale := by
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact iff_of_true (fun _ => ⟨d,rfl,fun _ _ => rfl⟩) (fun _ => ⟨d,h⟩)
    constructor
    · intro g _
      obtain ⟨a,la,sa⟩ := g lt
      exact ⟨a,la,fun k hk => (sa k hk).trans (h.2 k (hk.trans lt))⟩
    · intro g _
      obtain ⟨a,la,sa⟩ := g (lt.trans_le l)
      exact ⟨a,la,fun k hk => (sa k hk).trans (h.2 k (hk.trans lt)).symm⟩
  have hd : (word d.val).atPos d.atScale d.exponent.len = length d.val :=
    Word.at_rank _ _ (fun _ => ⟨d,rfl,fun _ _ => rfl⟩)
  have he := (word e.val).at_rank e.atScale
    (show length d.val < (word e.val).len → e.atScale (length d.val) from fun _ => ⟨d,h⟩)
  have eq := ((word e.val).increasing e.atScale).injective
    (((Word.common _ _ ha _ hd.le).symm.trans hd).trans he.symm)
  refine ⟨eq,?_⟩
  intro j hj
  have lt := ((word d.val).increasing d.atScale (hj.trans_eq eq.symm)).trans_eq hd
  unfold exponent
  rw [Word.sym_keep,Word.sym_keep,← Word.common _ _ ha j lt.le]
  exact h.2 _ lt

theorem has_branch (e : Scale.{u}) (hi : i < e.exponent.len) :
    ∃ d : Scale.{u}, d.exponent.branch e.exponent i ∧ length d.val < length e.val := by
  have l := ((word e.val).rank_iff e.atScale (word e.val).len i).mp hi
  obtain ⟨d,hd⟩ := (word e.val).member e.atScale i l
  have lt : length d.val < length e.val := hd.1.trans_lt l
  have m : Matches (word e.val) (length d.val) d.val := by rw [hd.1]; exact hd
  have g := exponent_branch m lt.le
  have eq := (word e.val).at_rank e.atScale
    (show length d.val < (word e.val).len → e.atScale (length d.val) from fun _ => ⟨d,m⟩)
  rw [((word e.val).increasing e.atScale).injective (eq.trans hd.1)] at g
  exact ⟨d,g,lt⟩

theorem branch_unique (h : d.exponent.branch e.exponent i)
    (g : f.exponent.branch e.exponent i) : d = f := by
  rcases lt_trichotomy d.val f.val with r|r|r
  · exact (Word.determined h g (exponent_lt r)).elim
  · exact ext_val r
  · exact (Word.determined g h (exponent_lt r)).elim

theorem shared_iff (hd : d.exponent.branch e.exponent i)
    (sg : e.exponent.sym i = 0) (ef : e.val < f.val) :
    e.exponent.Through f.exponent i ↔ f.val < d.val :=
  (Word.share_iff hd sg (exponent_lt ef)).trans exponent_compare

end Scale
end Dissertation.B045
