import SurrealAnalysis.Pairs.Stamp

/-! Local comparison by alternating triples. Only one possible
unmarked transition in either direction is relevant to an infinite count. -/
noncomputable section
universe u
namespace Dissertation.B045.Word
open Ordinal Order
variable {w : Word.{u}} {i j k : Ordinal.{u}} {P : Ordinal.{u} → Prop}

def uniform (w : Word.{u}) (i j : Ordinal.{u}) :=
  ∀ a b, i ≤ a → a < b → b < j → w.sym a = w.sym b

theorem uniform.eq (m : w.uniform i j) {a b} (l : i ≤ a) (r : a < j)
    (u : i ≤ b) (v : b < j) : w.sym a = w.sym b := by
  rcases lt_trichotomy a b with h|h|h
  · exact m a b l h v
  · rw [h]
  · exact (m b a u h r).symm

theorem flat_single (u : i ≤ j) (v : j ≤ w.len)
    (h : ∀ a b, i ≤ a → a < b → b < j → P a → P b → False) : w.flat P i j := by
  by_cases t : ∃ a, i ≤ a ∧ a < j ∧ P a
  · obtain ⟨a,l,r,b⟩ := t
    exact ((flat_empty l (r.le.trans v) (fun k hk g z => h k a hk g r z b)).trans
      (w.flat_step P (r.trans_le v))).trans
      (flat_empty (succ_le_of_lt r) v (fun k hk g z => h a k l ((lt_succ _).trans_le hk) g b z))
  exact flat_empty u v (fun k l r a => t ⟨k,l,r,a⟩)

theorem uniform.flat_marker (m : w.uniform i j) (u : i ≤ j) (v : j ≤ w.len) :
    w.flat w.marker i j := by
  apply flat_single u v
  intro a b l r g _ h
  obtain ⟨k,t,s,e⟩ := h.1 _ r
  have eq := m k b (l.trans t) s g
  rw [sym,sym,if_pos (s.trans (g.trans_le v)),if_pos (g.trans_le v)] at eq
  cases f : w.plus k <;> cases z : w.plus b <;> simp_all

theorem no_triple (u : i ≤ j) (A B : ℕ)
    (colors : ∀ k, i ≤ k → k < j → w.sym k = A ∨ w.sym k = B)
    (no : ∀ a b c, i ≤ a → a < b → b < c → c < j →
      w.sym a = A → w.sym b = B → w.sym c = A → False)
    (f : ∀ a b, i ≤ a → a ≤ b → b ≤ j → w.uniform a b → w.flat P a b) :
    w.flat P i j := by
  let S := {k | i ≤ k ∧ k < j ∧ w.sym k = A}
  by_cases h : S.Nonempty
  · let a := sInf S
    obtain ⟨l,r,g⟩ := (show i ≤ a ∧ a < j ∧ w.sym a = A from csInf_mem h)
    have pre (k) (b : i ≤ k) (c : k < a) : w.sym k = B :=
      (colors k b (c.trans r)).resolve_left fun q => (not_le_of_gt c) (csInf_le' (s := S) ⟨b,c.trans r,q⟩)
    apply (f i a le_rfl l r.le (fun _ _ s t u =>
      (pre _ s (t.trans u)).trans (pre _ (s.trans t.le) u).symm)).trans
    let T := {k | a < k ∧ k < j ∧ w.sym k = B}
    have mid (k) (b : a ≤ k) (c : k < j) (q : k ∉ T) : w.sym k = A := by
      rcases b.eq_or_lt with e|e
      · rwa [← e]
      exact (colors k (l.trans b) c).resolve_right fun z => q ⟨e,c,z⟩
    by_cases ht : T.Nonempty
    · let b := sInf T
      obtain ⟨s,t,z⟩ := (show a < b ∧ b < j ∧ w.sym b = B from csInf_mem ht)
      have p (k) (g : a ≤ k) (r : k < b) : w.sym k = A :=
        mid _ g (r.trans t) (fun m => (not_le_of_gt r) (csInf_le' m))
      have q (k) (g' : b ≤ k) (r' : k < j) : w.sym k = B := by
        rcases g'.eq_or_lt with e|e
        · rwa [← e]
        exact (colors _ (l.trans (s.le.trans g')) r').resolve_left (no a b k l s e r' g z)
      exact (f a b l s.le t.le (fun _ _ j k o =>
        (p _ j (k.trans o)).trans (p _ (j.trans k.le) o).symm)).trans
        (f b _ (l.trans s.le) t.le le_rfl (fun _ _ j k o =>
        (q _ j (k.trans o)).trans (q _ (j.trans k.le) o).symm))
    · exact f a _ l r.le le_rfl (fun _ _ j k o =>
        (mid _ j (k.trans o) (fun m => ht ⟨_,m⟩)).trans
          (mid _ (j.trans k.le) o (fun m => ht ⟨_,m⟩)).symm)
  · have p (k) (l : i ≤ k) (r : k < j) : w.sym k = B :=
      (colors _ l r).resolve_left (fun g => h ⟨_,l,r,g⟩)
    exact f _ _ le_rfl u le_rfl fun _ _ l r g =>
      (p _ l (r.trans g)).trans (p _ (l.trans r.le) g).symm

theorem colors (w : Word.{u}) (k) (h : k < w.len) : w.sym k = 0 ∨ w.sym k = 2 := by
  rw [sym,if_pos h]
  split <;> simp

theorem marker_between {a b} (v : b < w.len)
    (l : a < b) (g : w.sym a = 2) (h : w.sym b = 0) :
    ∃ k, a < k ∧ k ≤ b ∧ w.marker k := by
  let S := {k | a < k ∧ w.sym k = 0}
  have e : S.Nonempty := ⟨b,l,h⟩
  let m := sInf S
  have t : m ≤ b := csInf_le' (s := S) ⟨l,h⟩
  obtain ⟨u,r⟩ := (show a < m ∧ w.sym m = 0 from csInf_mem e)
  have q : w.plus m = false := by
    rw [sym,if_pos (t.trans_lt v)] at r
    cases s : w.plus m <;> simp_all
  refine ⟨m,u,t,?_,.inl q⟩
  intro j hj
  have pos (y) (lt : y < m) (b : w.sym y = 2) : w.plus y ≠ w.plus m := by
    rw [sym,if_pos (lt.trans_le (t.trans v.le))] at b
    intro f
    rw [f,q] at b
    contradiction
  rcases le_or_gt j a with w|w
  · exact ⟨a,w,u,pos _ u g⟩
  exact ⟨j,le_rfl,hj,pos _ hj ((colors _ _ (hj.trans_le (t.trans v.le))).resolve_left
    fun m' => (not_le_of_gt hj) (csInf_le' (s := S) ⟨w,m'⟩))⟩

end Dissertation.B045.Word
