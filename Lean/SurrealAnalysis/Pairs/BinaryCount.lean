import SurrealAnalysis.Pairs.Binary

/-! Count the pair markers of every binary address. A last positive
block is pending precisely when a later minus will complete the pair. -/
noncomputable section
universe u
namespace Dissertation.B045.Dyadic
open Address Ordinal Order
open Dissertation.B060 (length)
open scoped Classical

def last (w : List Bool) := w.getLast?.getD false
def pending (z : Word.{u}) (i : Ordinal.{u}) (b : Bool) : Ordinal.{u} :=
  if b = true ∧ ¬(∀ k, i ≤ k → k < z.len → z.plus k = true) then 1 else 0

theorem snoc_pairs (w : List Bool) (b : Bool) :
    pairs (w++[b]) = pairs w + if !(last w) && b then 1 else 0 := by
  have aux (v : List Bool) (a : Bool) :
      rises a (v++[b]) = rises a v + if !(v.getLast?.getD a) && b then 1 else 0 := by
    induction v generalizing a with
    | nil => simp [rises]
    | cons c v ih =>
      rw [List.cons_append,rises,rises,ih,add_assoc]
      cases v with
      | nil => simp
      | cons d u => simp [List.getLast?_eq_getLast]
  rw [pairs,pairs,aux,add_assoc,last]

theorem marker_next (z : Word.{u}) (j : Ordinal.{u}) :
    z.marker (succ j) ↔ z.plus j ≠ z.plus (succ j) ∧
      (z.plus (succ j) = false ∨ ∀ k, succ j ≤ k → k < z.len → z.plus k = true) := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨k,l,r,g⟩ := h j (lt_succ _)
    rwa [← l.antisymm (lt_succ_iff.mp r)] at g
  · exact fun g _ l => ⟨_,lt_succ_iff.mp l,lt_succ _,g⟩

theorem update_count (z : Word.{u}) (j : Ordinal.{u}) (l : succ j < z.len) :
    z.rank z.marker (succ (succ j)) + pending z (succ (succ j)) (z.plus (succ j)) =
      z.rank z.marker (succ j) + pending z (succ j) (z.plus j) +
        (if !(z.plus j) && z.plus (succ j) then 1 else 0) := by
  have f : (∀ k, succ j ≤ k → k < z.len → z.plus k = true) ↔
      z.plus (succ j) = true ∧ ∀ k, succ (succ j) ≤ k → k < z.len → z.plus k = true := by
    constructor
    · exact fun g => ⟨g _ le_rfl l,fun k a => g _ ((le_succ _).trans a)⟩
    rintro ⟨a,b⟩ k r g
    rcases r.eq_or_lt with rfl|r
    · exact a
    exact b k (succ_le_of_lt r) g
  rw [Word.rank_next l]
  unfold pending
  cases a : z.plus j <;> cases b : z.plus (succ j) <;>
    by_cases p : ∀ k, succ (succ j) ≤ k → k < z.len → z.plus k = true <;>
      simp only [decide_eq_true_eq,marker_next,f,a,b,p,not_false_eq_true,not_true_eq_false] <;>
      simp [Ordinal.add_one_eq_succ]
  simp_all [succ_le_iff]
  split
  next h => obtain ⟨i,a,b,c⟩ := h; have := p i a b; simp_all
  next => rw [add_zero]

theorem first_two : (word (value.{u} [])).plus 0 = true ∧
    (word (value.{u} [])).plus 1 = false := by
  have p : (word (0:Surreal.{u})).Prefix (word (value [])) :=
    min_prefix (.inl ⟨le_rfl,(inside []).1.le,fun _ _ _ => by
      rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _⟩)
  have q : (word (1:Surreal.{u})).Prefix (word (value [])) := by
    have h := half_gap.{u} 0
    rw [Surreal.powHalf_zero] at h
    exact h.to_prefix (abs_lt.mpr ⟨by linarith only [(inside.{u} []).1],by linarith only [(inside.{u} []).2]⟩)
  have g := visible p (inside []).1
  have s := hidden q (inside []).2
  rw [Dissertation.B060.length_zero,Word.sym] at g
  rw [one_length,Word.sym] at s
  constructor
  · split_ifs at g <;> simp_all
  · split_ifs at s
    simp_all

theorem length_succ (w : List Bool) (b : Bool) :
    length (value.{u} (w++[b])) = succ (length (value w)) := by
  rw [(binary_length _).1,(binary_length _).1,List.length_append,List.length_singleton,
    show w.length+1+2 = w.length+2+1 by omega,Nat.cast_succ]; rfl

theorem prefix_count (w : List Bool) (z : Word.{u}) (p : (word (value w)).Prefix z) :
    (∃ j, length (value.{u} w) = succ j ∧ z.plus j = last w) ∧
    z.rank z.marker (length (value.{u} w)) + pending z (length (value w)) (last w) = pairs w := by
  induction w using List.reverseRecOn with
  | nil =>
    have e : length (value.{u} []) = succ 1 := by
      rw [(binary_length _).1]; simp [← Ordinal.add_one_eq_succ,one_add_one_eq_two]
    have l : (1:Ordinal.{u}) < (word (value [])).len := by
      change 1 < length (value.{u} []); rw [e]; exact lt_succ _
    have a := (p.2 _ (zero_lt_one.trans l)).symm.trans first_two.1
    have b := (p.2 _ l).symm.trans first_two.2
    have g : ¬z.marker 0 := by
      intro h
      rcases h.2 with h|h
      · rw [a] at h; contradiction
      · exact Bool.false_ne_true (b.symm.trans (h 1 zero_le_one (l.trans_le p.1)))
    have t : z.marker (succ 0) := (marker_next _ _).mpr
      ⟨by simpa only [succ_zero,a,b] using (by decide : true ≠ false),.inl (by rwa [succ_zero])⟩
    rw [succ_zero] at t
    refine ⟨⟨1,e,b⟩,?_⟩
    rw [e,Word.rank_next (l.trans_le p.1),show (1:Ordinal.{u}) = succ 0 from succ_zero.symm,
      Word.rank_next (zero_lt_one.trans (l.trans_le p.1))]
    simp [pending,last,pairs,rises,g,t]
  | append_singleton w b ih =>
    obtain ⟨r,s,l⟩ := binary_step.{u} w b
    obtain ⟨⟨j,e,a⟩,c⟩ := ih (chain_prefix r p)
    have z' := (p.2 (length (value w)) l).symm.trans s
    have v : last (w++[b]) = b := by simp [last]
    refine ⟨⟨_,length_succ w b,z'.trans v.symm⟩,?_⟩
    rw [length_succ,v,snoc_pairs,Nat.cast_add,← c,← a,← z',e,
      update_count _ _ (by rw [← e]; exact l.trans_le p.1)]
    split <;> simp

theorem agrees (a : D.{u}) : phi a.val = pairCount a := by
  obtain ⟨x,w,rfl⟩ := a
  rw [compute,phi,← Word.rank_count]
  have h := (prefix_count w (word (value.{u} w)) ⟨le_rfl,fun _ _ => rfl⟩).2
  have g : ∀ k, length (value.{u} w) ≤ k → k < (word (value.{u} w)).len → (word (value.{u} w)).plus k = true :=
    fun _ l r => ((not_lt_of_ge l) r).elim
  rw [pending,if_neg (fun f => f.2 g),add_zero] at h
  exact h

end Dissertation.B045.Dyadic
