import SurrealAnalysis.Pairs.FiniteSharp
import SurrealAnalysis.Passing.Passing
import SurrealAnalysis.Trees.P2SignSequence

/-! The second family in Theorem 32(3). Append the two smallest
powers last. Thus the odd and even exponents remain in descending order. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures.Stripes
open Ordinal _root_.Order Dissertation.B045 Dissertation.B045.Scale Dissertation.B045.Address
open Dissertation.B060 (length length_zero length_ordinal)
open Dissertation.SurdReview Dissertation.B047
variable {x y z : Surreal.{u}} {e f : Scale.{u}} {k : Ordinal.{u}}

def terms : ℕ → Ordinal.{u} → Surreal.{u} × Surreal.{u}
  | 0, _ => (0,0)
  | n+1, i =>
    let p := terms n (succ (succ i))
    (p.1 + toSurreal (omega0 ^ succ i), p.2 + -toSurreal (omega0 ^ i))

theorem scale (i : Ordinal.{u}) : ∃ d : Scale.{u}, short d i ∧ d.val = toSurreal (omega0 ^ i) := by
  obtain ⟨d,h⟩ := onto (toSurreal i)
  refine ⟨d,⟨?_,?_⟩,by rw [← scale_value,h,Passing.omega_ordinal]⟩
  · rw [← (power_matches d).1,h,length_ordinal]
  intro j l
  rw [← power_sym,h]
  apply first_plus
  rwa [Dissertation.B049.fixed]

theorem segment (a : Appended x y e) (h : short e k) (i) (l : length x ≤ i) (r : i < length y) :
    (word y).sym i = if x < y then 2 else 0 := by
  rcases l.eq_or_lt with rfl|p
  · exact a.sign
  obtain ⟨j,g⟩ := a.visits p r
  rw [(a.at_visit g).2.2,h.2 _ (g.1.trans_eq h.1)]

theorem pair (a : Appended x y e) (b : Appended y z f)
    (p : short e (succ k)) (q : short f k) (u : x < y) (v : z < y) (ends : Ends x) :
    Ends z ∧ phi z = phi x + 1 := by
  have pos (i) (l : length x ≤ i) (r : i < length y) : (word z).plus i = true := by
    have m := segment a p i l r
    rw [if_pos u,Word.sym,if_pos (show i < (word y).len from r),b.pref.2 i r] at m
    split at m <;> simp_all
  have neg (i) (l : length y ≤ i) (r : i < length z) : (word z).plus i = false := by
    have m := segment b q i l r
    rw [if_neg v.asymm,Word.sym,if_pos (show i < (word z).len from r)] at m
    split at m <;> simp_all
  constructor
  · intro i h
    exact ⟨max i (length y),le_max_left _ _,max_lt h b.lt,
      (segment b q _ (le_max_right _ _) (max_lt h b.lt)).trans (if_neg v.asymm)⟩
  have l := a.lt
  have r := b.lt
  have pre := chain_prefix a.pref b.pref
  have m : (word z).marker (length y) := by
    refine ⟨fun j t => ⟨max j (length x),le_max_left _ _,max_lt t l,?_⟩,
      Or.inl (neg _ le_rfl r)⟩
    rw [pos _ (le_max_right _ _) (max_lt t l),neg _ le_rfl r]; decide
  rw [phi,← Word.rank_count,← ends.rank pre]
  apply Word.rank_interval (l.trans r).le le_rfl (fun _ => length y)
  · exact fun _ _ => ⟨l.le,r,m⟩
  · intro i j ij hj
    rw [Ordinal.lt_one_iff_zero.mp hj] at ij
    exact (ij.not_le (Ordinal.zero_le _)).elim
  intro i g h w
  refine ⟨0,zero_lt_one,?_⟩
  rcases lt_trichotomy i (length y) with t|t|t
  · have bad := w.2.resolve_left (by rw [pos i g t]; decide)
    exact (Bool.false_ne_true ((neg _ le_rfl r).symm.trans (bad _ t.le r))).elim
  · exact t.symm
  obtain ⟨j,hj,jl,d⟩ := w.1 _ t
  exact (d ((neg _ hj (jl.trans h)).trans (neg i t.le h).symm)).elim

theorem counts (n : ℕ) (i : Ordinal.{u}) :
    let p := terms n i
    high p.1 i ∧ high p.2 i ∧ constant p.1 2 ∧ constant p.2 0 ∧
    Ends (p.1+p.2) ∧ phi (p.1+p.2) = n := by
  induction n generalizing i with
  | zero =>
    simp only [terms,zero_add,Nat.cast_zero]
    exact ⟨high.zero _,high.zero _,by simp [constant],by simp [constant],Ends.zero,phi_zero⟩
  | succ n ih =>
    let t := terms n (succ (succ i))
    obtain ⟨a,b,c,d,g,r⟩ := ih (succ (succ i))
    obtain ⟨e,p,l⟩ := scale (succ i)
    obtain ⟨f,q,m⟩ := scale i
    obtain ⟨ax,hx⟩ := append a p.level (y := e.val) (.inl rfl)
    obtain ⟨by',hy⟩ := append (b.mono (le_succ _)) q.level (y := -f.val) (.inr rfl)
    have pp := lt_add_of_pos_right t.1 e.pos
    have nn := add_lt_of_neg_right t.2 (neg_neg_of_pos f.pos)
    simp only [terms,← l,← m]
    refine ⟨hx.mono (le_succ _),hy,c.append ax p (if_pos pp),d.append by' q (if_neg nn.asymm),?_⟩
    rw [add_add_add_comm,← add_assoc]
    obtain ⟨u,s⟩ := append (a.add b) p.level (y := e.val) (.inl rfl)
    obtain ⟨v,_⟩ := append s q.level (y := -f.val) (.inr rfl)
    rw [Nat.cast_succ,← r]
    exact pair u v p q (lt_add_of_pos_right _ e.pos) (add_lt_of_neg_right _ (neg_neg_of_pos f.pos)) g

theorem one_pair {n : ℕ} (h : constant x n) (l : 0 < length x) : phi x = 1 := by
  refine le_antisymm h.le_one (one_le_iff_pos.mpr ?_)
  have m : (word x).marker 0 := by
    refine ⟨fun _ t => (t.not_le (Ordinal.zero_le _)).elim,?_⟩
    cases b : (word x).plus 0
    · exact .inl rfl
    right
    intro j _ t
    have e := (h j t).trans (h 0 l).symm
    rw [Word.sym,if_pos t,Word.sym,if_pos (show 0 < (word x).len from l),b] at e
    split at e <;> simp_all
  rw [phi,← Word.rank_count]
  exact (Ordinal.zero_le _).trans_lt (Word.rank_strict m l)

theorem displayed (n : ℕ) :
    let p := terms (n+1) (0 : Ordinal.{u})
    phi p.1 = 1 ∧ phi p.2 = 1 ∧ phi (p.1+p.2) = ↑(n+1) := by
  obtain ⟨_,_,c,d,_,h⟩ := counts (n+1) (0 : Ordinal.{u})
  refine ⟨one_pair c ?_,one_pair d ?_,h⟩
  · obtain ⟨e,p,l⟩ := scale (succ (0 : Ordinal.{u}))
    have a := (counts n (succ (succ (0 : Ordinal.{u})))).1
    simp only [terms,← l]
    exact (Ordinal.zero_le _).trans_lt (append a p.level (y := e.val) (.inl rfl)).1.lt
  obtain ⟨f,q,m⟩ := scale (0 : Ordinal.{u})
  have b := (counts n (succ (succ (0 : Ordinal.{u})))).2.1
  simp only [terms,← m]
  exact (Ordinal.zero_le _).trans_lt
    (append (b.mono (le_succ _)) q.level (y := -f.val) (.inr rfl)).1.lt

end Dissertation.Phase2.Measures.Stripes
