import SurrealAnalysis.Runs.Append

noncomputable section
universe u
namespace Dissertation.B045
open Address Ordinal Order
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {w : Word.{u}} {i j t : Ordinal.{u}}

theorem Word.rank_interval (u : i ≤ j) (v : j ≤ w.len) (f : Ordinal.{u} → Ordinal.{u})
    (bounds : ∀ a < t, i ≤ f a ∧ f a < j ∧ w.marker (f a))
    (inc : ∀ a b, a < b → b < t → f a < f b)
    (full : ∀ k, i ≤ k → k < j → w.marker k → ∃ a < t, f a = k) :
    w.rank w.marker j = w.rank w.marker i + t := by
  let r := w.rank w.marker
  have aux : ∀ b ≤ t, ∀ k, i ≤ k → k ≤ j →
      (∀ a < b, f a < k) → (∀ a < t, f a < k → a < b) → r k = r i + b := by
    intro b
    induction b using Ordinal.induction with
    | h b ih =>
      intro hb k l g before after
      have eq (a) (ha : a < b) : r (f a) = r i + a :=
        ih a ha (ha.le.trans hb) _ (bounds _ (ha.trans_le hb)).1
          (bounds _ (ha.trans_le hb)).2.1.le
          (fun c hc => inc _ _ hc (ha.trans_le hb)) (fun c hc lt =>
            lt_of_not_ge fun ge => by
              rcases ge.eq_or_lt with z|z
              · rw [z] at lt; exact lt_irrefl _ lt
              exact lt.asymm (inc _ _ z hc))
      apply le_antisymm
      · by_contra! lt
        let p := w.atPos w.marker (r i+b)
        have pk : p < k := (w.rank_iff _ _ _).mp lt
        have ip : i ≤ p := (w.rank_ge _ i).trans ((w.increasing _).monotone (le_add_right _ _))
        have m : w.marker p := w.member _ _ (pk.trans_le (g.trans v))
        have e : r p = r i+b := (w.increasing _).injective (w.at_rank _ (fun _ => m))
        obtain ⟨a,ha,x⟩ := full _ ip (pk.trans_le g) m
        have z := after a ha (x.trans_lt pk)
        exact (add_lt_add_left z (r i)).ne ((eq _ z).symm.trans ((congrArg r x).trans e))
      · by_contra! lt
        have h : r i ≤ r k := w.rank_mono _ l
        have z : r k - r i < b := (add_lt_add_iff_left (r i)).mp
          (by rw [Ordinal.add_sub_cancel_of_le h]; exact lt)
        have m : r (f (r k-r i)) < r k := Word.rank_strict (bounds _ (z.trans_le hb)).2.2 (before _ z)
        rw [eq _ z,Ordinal.add_sub_cancel_of_le h] at m
        exact lt_irrefl _ m
  exact aux t le_rfl j u le_rfl (fun a l => (bounds a l).2.1) (fun _ l _ => l)

def Ends (x : Surreal.{u}) :=
  ∀ i < length x, ∃ j, i ≤ j ∧ j < length x ∧ (word x).sym j = 0

theorem Ends.zero : Ends (0:Surreal.{u}) := by
  intro i h
  rw [Dissertation.B060.length_zero] at h
  exact (not_lt_of_ge (Ordinal.zero_le _) h).elim

theorem Ends.rank (h : Ends x) (p : (word x).Prefix (word y)) :
    (word y).rank (word y).marker (length x) = phi x := by
  have same (i) (u : i < length x) : (word x).marker i ↔ (word y).marker i := by
    obtain ⟨j,a,b,c⟩ := h i u
    change j < (word x).len at b
    rw [Word.sym,if_pos b] at c
    have m : (word x).plus j = false := by cases z : (word x).plus j <;> simp_all
    have l : ¬ (∀ k, i ≤ k → k < (word x).len → (word x).plus k = true) :=
      fun f => by simpa [m] using f j a b
    have r : ¬ (∀ k, i ≤ k → k < (word y).len → (word y).plus k = true) :=
      fun f => by simpa [← p.2 _ b,m] using f j a (b.trans_le p.1)
    rw [Word.marker,Word.marker,p.2 i u]
    simp only [l,r,or_false]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro f k g
      obtain ⟨v,d,e,t⟩ := f k g
      exact ⟨v,d,e,by rwa [← p.2 _ (e.trans u)]⟩
    · intro f k g
      obtain ⟨v,d,e,t⟩ := f k g
      exact ⟨v,d,e,by rwa [p.2 _ (e.trans u)]⟩
  have le (w z : Word.{u}) (a : length x ≤ w.len) (b : length x ≤ z.len)
      (g : ∀ i < length x, w.marker i ↔ z.marker i) :
      w.rank w.marker (length x) ≤ z.rank z.marker (length x) := by
    by_contra! t
    have v := (w.rank_iff _ _ _).mp t
    have u := w.common w.marker (v := z) (Q := z.marker)
      (d := w.atPos w.marker (z.rank z.marker (length x))) (fun i l =>
        ⟨fun m _ => (g _ (l.trans_lt v)).mp (m ((l.trans_lt v).trans_le a)),
         fun m _ => (g _ (l.trans_lt v)).mpr (m ((l.trans_lt v).trans_le b))⟩) _ le_rfl
    exact (not_le_of_gt v) ((z.rank_ge _ _).trans_eq u.symm)
  rw [phi,← Word.rank_count]
  exact le_antisymm (le _ _ p.1 le_rfl (fun _ t => (same _ t).symm))
    (le _ _ le_rfl p.1 same)

end Dissertation.B045
