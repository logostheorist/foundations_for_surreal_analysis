import SurrealAnalysis.Transfer.P2WitnessModels

/-! A finite ordered-field system for a piece of the diagram.
Variables are indexed by the values in the source, including values
of subterms. Only finitely many variables occur. Each occurrence
of P fixes one answer and one guard using standard integers, order
comparisons or a lower bound by the running parameter. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open scoped Classical
variable {K : Type u} {F : Type v}

inductive Atom (K : Type u) where
  | nat (x : K) (n : ℕ)
  | plus (x y z : K)
  | neg (x y : K)
  | times (x y z : K)
  | inv (x y : K)
  | lt (x y : K)
  | large (x : K)

def Atom.holds [LinearOrderedField F] (p : K → F) (t : F) : Atom K → Prop
  | .nat x n => p x = n
  | .plus x y z => p x + p y = p z
  | .neg x y => -p x = p y
  | .times x y z => p x * p y = p z
  | .inv x y => (p x)⁻¹ = p y
  | .lt x y => p x < p y
  | .large x => t < p x

variable [LinearOrderedField K]

def Correct (S : Finset (Atom K)) :=
  ∀ a ∈ S, match a with
  | .large x => ∀ n : ℕ, (n : K) < x
  | a => Atom.holds (id : K → K) 0 a

def Realized (S : Finset (Atom K)) (p : K → ℝ) :=
  ∀ a ∈ S, match a with
  | .large x => ∀ n : ℕ, p x ≠ n
  | a => Atom.holds p 0 a

def Enforce (P : (K → ℝ) → Prop) :=
  ∃ S : Finset (Atom K), Correct S ∧ ∀ p, Realized S p → P p

theorem Enforce.weaken {P Q : (K → ℝ) → Prop} (a : Enforce P) (h : ∀ p, P p → Q p) :
    Enforce Q := by
  obtain ⟨s,c,r⟩ := a
  exact ⟨s,c,fun p w => h p (r p w)⟩

theorem Enforce.pair {P Q : (K → ℝ) → Prop} (a : Enforce P) (b : Enforce Q) :
    Enforce (fun p => P p ∧ Q p) := by
  obtain ⟨s,c,r⟩ := a
  obtain ⟨t,d,u⟩ := b
  refine ⟨s ∪ t,fun x h => ?_,fun p w => ?_⟩
  · rcases Finset.mem_union.mp h with h|h
    · exact c _ h
    · exact d _ h
  exact ⟨r p fun x h => w x (Finset.mem_union_left _ h),
    u p fun x h => w x (Finset.mem_union_right _ h)⟩

theorem Enforce.trivial {P : (K → ℝ) → Prop} (h : ∀ p, P p) : Enforce P :=
  ⟨∅,by simp [Correct],fun p _ => h p⟩

theorem Enforce.finite {I : Type*} (s : Finset I) (P : I → (K → ℝ) → Prop)
    (h : ∀ i, Enforce (P i)) : Enforce (fun p => ∀ i ∈ s, P i p) := by
  induction s using Finset.induction_on with
  | empty => exact .trivial (by simp)
  | @insert i s _ ih =>
    exact ((h i).pair ih).weaken (by simp)

theorem force_lt {x y : K} (h : x < y) : Enforce (fun p : K → ℝ => p x < p y) := by
  refine ⟨{.lt x y},?_,fun _ q => q (.lt x y) (Finset.mem_singleton_self _)⟩
  intro a m
  rw [Finset.mem_singleton.mp m]
  exact h

theorem force_nat {x : K} {n : ℕ} (h : x = n) : Enforce (fun p : K → ℝ => p x = n) := by
  refine ⟨{.nat x n},?_,fun _ q => q (.nat x n) (Finset.mem_singleton_self _)⟩
  intro a m
  rw [Finset.mem_singleton.mp m]
  exact h

theorem force_order (x y : K) :
    Enforce (fun p : K → ℝ => (p x = p y ↔ x = y) ∧ (p x < p y ↔ x < y)) := by
  rcases lt_trichotomy x y with l|rfl|r
  · exact (force_lt l).weaken fun _ h => ⟨iff_of_false h.ne l.ne,iff_of_true h l⟩
  · exact .trivial (by simp)
  exact (force_lt r).weaken fun _ h => ⟨iff_of_false h.ne' r.ne',iff_of_false h.not_lt r.not_lt⟩

theorem force_step (x : K) :
    Enforce (fun p : K → ℝ => p (B064.step x) = B064.step (p x)) := by
  by_cases h : x < 0
  · exact (((force_order x 0).pair (force_nat (K := K) (x := 0) (n := 0) (by simp)))).weaken
      fun p a => by
        have z : p 0 = 0 := by simpa using a.2
        rw [B064.step,if_pos h,z,B064.step,if_pos (((a.1.2.mpr h).trans_eq z))]
  · have b := (force_order x 0).pair (force_nat (K := K) (x := 0) (n := 0) (by simp))
    exact (b.pair (force_nat (K := K) (x := 1) (n := 1) (by simp))).weaken fun p a => by
      have z : p 0 = 0 := by simpa using a.1.2
      have e : p 1 = 1 := by simpa using a.2
      have q := a.1.1.2
      rw [z] at q
      rw [B064.step,if_neg h,e,B064.step,if_neg (mt q.mp h)]

theorem force_noninteger (x : K) (h : ¬∃ n : ℕ, x = n) :
    Enforce (fun p : K → ℝ => ¬ ∃ n : ℕ, p x = n) := by
  by_cases u : ∃ n : ℕ, x < n
  · let n := Nat.find u
    have l : x < n := Nat.find_spec u
    have a := (force_lt l).pair (force_nat (K := K) (x := (n : K)) rfl)
    cases e : n with
    | zero =>
      exact a.weaken fun _ q ⟨m,v⟩ => by
        have r := q.1.trans_eq q.2
        rw [e,Nat.cast_zero,v] at r
        exact (Nat.cast_nonneg _).not_lt r
    | succ j =>
      have k : (j : K) < x := lt_of_le_of_ne
        (le_of_not_gt (Nat.find_min u (show j < n by rw [e]; exact Nat.lt_succ_self _)))
        (fun v => h ⟨_,v.symm⟩)
      exact (a.pair ((force_lt k).pair (force_nat (K := K) (x := (j : K)) rfl))).weaken
        fun _ q ⟨m,v⟩ => by
          have r := q.1.1.trans_eq q.1.2
          have s := q.2.2.symm.trans_lt q.2.1
          rw [v,e] at r
          rw [v] at s
          exact (Nat.cast_lt.mp r).not_le (Nat.succ_le_of_lt (Nat.cast_lt.mp s))
  · refine ⟨{.large x},?_,?_⟩
    · intro a m
      rw [Finset.mem_singleton.mp m]
      exact fun n => lt_of_le_of_ne (le_of_not_gt fun v => u ⟨n,v⟩) (fun v => h ⟨_,v.symm⟩)
    · rintro p q ⟨m,v⟩
      exact (show ∀ n : ℕ, p x ≠ n from q (.large x) (Finset.mem_singleton_self _)) m v

theorem force_mark (x : K) :
    Enforce (fun p : K → ℝ => p (B064.mark 1 x) = B064.mark 1 (p x)) := by
  by_cases h : ∃ n : ℕ, x = n
  · obtain ⟨n,e⟩ := h
    exact ((force_nat e).pair (force_nat (K := K) (x := 1) (n := 1) (by simp))).weaken
      fun _ a => by
        rw [(mark_iff _).mpr ⟨n,e⟩,(mark_iff _).mpr ⟨n,a.1⟩]
        simpa using a.2
  exact ((force_noninteger x h).pair (force_nat (K := K) (x := 0) (n := 0) (by simp))).weaken
    fun _ a => by
      rw [B064.mark,if_neg h,B064.mark,if_neg a.1]
      simpa using a.2

end Dissertation.Phase2.Witness.Naturals
