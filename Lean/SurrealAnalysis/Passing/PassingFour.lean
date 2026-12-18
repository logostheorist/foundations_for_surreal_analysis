import SurrealAnalysis.Passing.FixedTail
import SurrealAnalysis.Exponential.LeaderGraph
import SurrealAnalysis.Reduction.ChainExamples

/-! Correction 140. Stopping at a real number is an additional early
exit. We allow any predicate in its place, including the empty one. -/

noncomputable section
universe u
namespace Dissertation.Passing.Iteration
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.B060 (length length_neg)
open Dissertation.LeaderGraph (leader_bound leader_ne)
open Classical

variable {x y b a : Surreal.{u}}

/-- The printed pointwise condition has no greatest finite length. -/
theorem pointwise_unbounded :
    ¬ ∃ n : ℕ, ChainReview.FirstSequence.{u} n ∧
      ∀ m, ChainReview.FirstSequence.{u} m → m ≤ n :=
  ChainReview.no_longest

theorem same_sign (r : Red b a) : (b < 0 ∧ a < 0) ∨ (0 < b ∧ 0 < a) := by
  rcases le_or_gt b 0 with h | h
  · have l := (cell_test.mp r).2
    rw [(alpha_zero_iff b).mpr h,emb_zero] at l
    exact Or.inl ⟨r.1.trans l,l⟩
  · exact Or.inr ⟨h,h.trans r.1⟩

theorem recorded_ne_zero (r : Red b a) : b ≠ 0 ∧ a ≠ 0 := by
  rcases same_sign r with h | h
  · exact ⟨h.1.ne,h.2.ne⟩
  · exact ⟨h.1.ne',h.2.ne'⟩

/-- At equal birthdays the absolute value itself is the unique scale. -/
theorem signed_monomial (h : Index x y) (e : length y = length x) :
    |x| = omegaMap y := by
  have eq : length |x| = length x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,length_neg]
  have lo : Dom |x| (omegaMap y) := (Dom.of_le (abs_abs x).le).trans h.1
  have hi : Dom (omegaMap y) |x| := h.2.trans (Dom.of_le (abs_abs x).ge)
  let d : Scale.{u} := ⟨|x|,abs_pos.mpr (leader_ne h),fun t p l r =>
    eq.trans_le (e.symm.trans_le ((omega_lower y).trans
      ((onto y).choose.first t p (l.trans lo) (hi.trans r))))⟩
  exact congrArg Scale.val (Scale.unique (e := d) (f := (onto y).choose) lo hi)

private theorem stabilize (X : ℕ → Surreal.{u}) (h : ∀ i, Index (X i) (X (i+1))) :
    ∃ N, ∀ i ≥ N, |X i| = omegaMap (X (i+1)) := by
  let L := fun i => length (X i)
  have down : Antitone L := antitone_nat_of_succ_le fun i =>
    (leader_bound (h i)).1.trans (leader_bound (h i)).2
  obtain ⟨N,m⟩ := csInf_mem (Set.range_nonempty L)
  refine ⟨N,fun i hi => signed_monomial (h i) ?_⟩
  exact (down (Nat.le_succ i)).antisymm
    ((down hi).trans (m.trans_le (csInf_le' (s := Set.range L) ⟨i+1,rfl⟩)))

/-- This is a theorem about two orbits passing at every stage. -/
theorem eventual_fixed (B A : ℕ → Surreal.{u})
    (ib : ∀ i, Index (B i) (B (i+1))) (ia : ∀ i, Index (A i) (A (i+1)))
    (r : ∀ i, Red (B i) (A i)) :
    ∃ N, omegaMap (B N) = B N ∧ omegaMap (A N) = A N := by
  obtain ⟨m,bm⟩ := stabilize B ib
  obtain ⟨n,an⟩ := stabilize A ia
  let N := max m n
  have pos (i : ℕ) (hi : N ≤ i) :
      B i = omegaMap (B (i+1)) ∧ A i = omegaMap (A (i+1)) := by
    have b := bm i ((le_max_left _ _).trans hi)
    have a := an i ((le_max_right _ _).trans hi)
    rcases same_sign (r i) with neg | pp
    · rw [abs_of_neg neg.1] at b
      rw [abs_of_neg neg.2] at a
      have lt := omega_strict (r (i+1)).1
      rw [← b,← a] at lt
      exact ((neg_lt_neg (r i).1).asymm lt).elim
    · rw [abs_of_pos pp.1] at b
      rw [abs_of_pos pp.2] at a
      exact ⟨b,a⟩
  exact ⟨N,fixed_tail (fun k => B (N+k)) (fun k => (pos (N+k) (Nat.le_add_right _ _)).1),
    fixed_tail (fun k => A (N+k)) (fun k => (pos (N+k) (Nat.le_add_right _ _)).2)⟩

/-- Padding at zero only totalizes the indexing function. A permitted
transition starts at a recorded pair, hence never uses this value. -/
def ind (x : Surreal.{u}) : Surreal.{u} := if h : x ≠ 0 then (index_exists h).choose else 0

theorem ind_spec (h : x ≠ 0) : Index x (ind x) := by
  rw [ind,dif_pos h]
  exact (index_exists h).choose_spec

def orbit (x : Surreal.{u}) : ℕ → Surreal.{u}
  | 0 => x
  | i+1 => ind (orbit x i)

theorem successor (i : ℕ) (h : orbit x i ≠ 0) :
    ∀ y, Index (orbit x i) y ↔ y = orbit x (i+1) := by
  have g : Index (orbit x i) (orbit x (i+1)) := ind_spec h
  exact fun y => ⟨fun q => index_unique q g,fun e => e.symm ▸ g⟩

variable (R : Surreal.{u} → Prop)

def Stop (x : Surreal.{u}) : Prop := R x ∨ omegaMap x = x

def Continue (b a : Surreal.{u}) : Prop :=
  Red b a ∧ ¬ Stop R b ∧ ¬ Stop R a

/-- Each recorded entry passes. Only a pair with a following recorded
entry has to pass both additional stopping checks. -/
def Prefix (b a : Surreal.{u}) (n : ℕ) : Prop :=
  (∀ i < n, Red (orbit b i) (orbit a i)) ∧
  (∀ i, i+1 < n → Continue R (orbit b i) (orbit a i))

def Greatest (b a : Surreal.{u}) (n : ℕ) : Prop :=
  Prefix R b a n ∧ ∀ m, Prefix R b a m → m ≤ n

theorem finite_stop (b a : Surreal.{u}) :
    ∃ i, ¬ Continue R (orbit b i) (orbit a i) := by
  by_contra! h
  have nz := fun i => recorded_ne_zero (h i).1
  obtain ⟨i,p,_⟩ := eventual_fixed (orbit b) (orbit a)
    (fun i => ind_spec (nz i).1) (fun i => ind_spec (nz i).2) (fun i => (h i).1)
  exact (h i).2.1 (.inr p)

/-- The first disallowed continuation determines the count. -/
theorem exact_count {k : ℕ}
    (before : ∀ i < k, Continue R (orbit b i) (orbit a i))
    (last : ¬ Continue R (orbit b k) (orbit a k)) :
    Greatest R b a (if Red (orbit b k) (orbit a k) then k+1 else k) := by
  split
  · rename_i ok
    refine ⟨⟨?_,fun i l => before i (Nat.lt_of_succ_lt_succ l)⟩,?_⟩
    · intro i l
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | lt
      · exact ok
      · exact (before i lt).1
    · exact fun m p => le_of_not_gt fun l => last (p.2 k l)
  · rename_i fail
    exact ⟨⟨fun i l => (before i l).1,fun i l => before i (Nat.lt_of_succ_lt l)⟩,
      fun m p => le_of_not_gt fun l => fail (p.1 k l)⟩

theorem zero_iff : Greatest R b a 0 ↔ ¬ Red b a := by
  constructor
  · intro h g
    have one : Prefix R b a 1 := by
      refine ⟨?_,fun i l => by omega⟩
      intro i l
      have e : i = 0 := by omega
      subst i
      exact g
    exact (Nat.not_succ_le_zero 0) (h.2 1 one)
  · intro g
    exact ⟨⟨fun i l => (Nat.not_lt_zero _ l).elim,fun i l => (Nat.not_lt_zero _ l).elim⟩,
      fun m p => le_of_not_gt fun l => g (p.1 0 l)⟩

theorem terminal_one (ok : Red b a) (stop : Stop R b ∨ Stop R a) : Greatest R b a 1 := by
  have last : ¬ Continue R (orbit b 0) (orbit a 0) :=
    fun h => stop.elim h.2.1 h.2.2
  have count := exact_count R (b := b) (a := a) (k := 0)
    (fun i h => (Nat.not_lt_zero i h).elim) last
  rw [if_pos (show Red (orbit b 0) (orbit a 0) from ok)] at count
  exact count

/-- The proof works on arbitrary inputs, in particular the admissible
pairs of Passing Theorem 4. -/
theorem passing_four (b a : Surreal.{u}) : ∃! n, Greatest R b a n := by
  have ex := finite_stop R b a
  have g := exact_count R (b := b) (a := a) (k := Nat.find ex)
    (fun _ lt => not_not.mp (Nat.find_min ex lt)) (Nat.find_spec ex)
  exact ⟨_,g,fun _ q => le_antisymm (g.2 _ q.1) (q.2 _ g.1)⟩

/-- Pair reduction with no common minus uses only the second clause. -/
theorem second_only {p q : ChainReview.Pair.{u}} (h : ChainReview.Red p q)
    (miss : ¬ SharedMinus p.1 q.1) :
    (ChainReview.Follows p.1 q.1 ∧ ¬ dyadic q.2) ∧ Greatest R p.1 q.1 0 :=
  ⟨h.2.resolve_left miss,(zero_iff R).mpr (fun r => miss r.2)⟩

end Dissertation.Passing.Iteration

#print axioms Dissertation.Passing.Iteration.pointwise_unbounded
#print axioms Dissertation.Passing.Iteration.same_sign
#print axioms Dissertation.Passing.Iteration.recorded_ne_zero
#print axioms Dissertation.Passing.Iteration.signed_monomial
#print axioms Dissertation.Passing.Iteration.eventual_fixed
#print axioms Dissertation.Passing.Iteration.successor
#print axioms Dissertation.Passing.Iteration.finite_stop
#print axioms Dissertation.Passing.Iteration.exact_count
#print axioms Dissertation.Passing.Iteration.zero_iff
#print axioms Dissertation.Passing.Iteration.second_only
#print axioms Dissertation.Passing.Iteration.terminal_one
#print axioms Dissertation.Passing.Iteration.passing_four
