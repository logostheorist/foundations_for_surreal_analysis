import SurrealAnalysis.Transfer.P2WitnessTrace

/-! The finite system of ordered-field constraints is assembled
bottom-up, including nested applications of the predicate. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language ClusterH
open scoped Classical
variable {K : Type u} [LinearOrderedField K] {n : ℕ}

theorem force_plus (x y : K) :
    Enforce (fun p : K → ℝ => p (x+y) = p x + p y) := by
  refine ⟨{.plus x y (x+y)},?_,fun _ q => Eq.symm (q (.plus x y (x+y))
    (Finset.mem_singleton_self _))⟩
  intro a m
  rw [Finset.mem_singleton.mp m]
  rfl

theorem force_times (x y : K) :
    Enforce (fun p : K → ℝ => p (x*y) = p x * p y) := by
  refine ⟨{.times x y (x*y)},?_,fun _ q => Eq.symm (q (.times x y (x*y))
    (Finset.mem_singleton_self _))⟩
  intro a m
  rw [Finset.mem_singleton.mp m]
  rfl

theorem force_neg (x : K) : Enforce (fun p : K → ℝ => p (-x) = -p x) := by
  refine ⟨{.neg x (-x)},?_,fun _ q => Eq.symm (q (.neg x (-x))
    (Finset.mem_singleton_self _))⟩
  intro a m
  rw [Finset.mem_singleton.mp m]
  rfl

theorem force_inv (x : K) : Enforce (fun p : K → ℝ => p x⁻¹ = (p x)⁻¹) := by
  refine ⟨{.inv x x⁻¹},?_,fun _ q => Eq.symm (q (.inv x x⁻¹)
    (Finset.mem_singleton_self _))⟩
  intro a m
  rw [Finset.mem_singleton.mp m]
  rfl

theorem force_term (e : Expr n) (x : Fin n → K) :
    Enforce (fun p : K → ℝ => p (e.run x) = e.run (p ∘ x)) := by
  induction e with
  | nat i => exact force_nat rfl
  | var i => exact .trivial (fun _ => rfl)
  | plus a b ha hb =>
    exact ((force_plus (a.run x) (b.run x)).pair (ha.pair hb)).weaken
      fun _ h => h.1.trans (congrArg₂ (· + ·) h.2.1 h.2.2)
  | times a b ha hb =>
    exact ((force_times (a.run x) (b.run x)).pair (ha.pair hb)).weaken
      fun _ h => h.1.trans (congrArg₂ (· * ·) h.2.1 h.2.2)
  | neg a h =>
    exact ((force_neg (a.run x)).pair h).weaken fun _ q => q.1.trans (congrArg Neg.neg q.2)
  | inv a h =>
    exact ((force_inv (a.run x)).pair h).weaken fun _ q => q.1.trans (congrArg Inv.inv q.2)
  | step a h =>
    exact ((force_step (a.run x)).pair h).weaken fun _ q => q.1.trans (congrArg B064.step q.2)
  | mark a h =>
    exact ((force_mark (a.run x)).pair h).weaken fun _ q =>
      q.1.trans (congrArg (B064.mark 1) q.2)

theorem force_test (d : Test language.{u+1} base.{u}) :
    Enforce (fun p : base.{u} → ℝ => Holds (inc ∘ p) d) := by
  cases d with
  | eq x y => exact (force_order x y).weaken fun _ h => inc.injective.eq_iff.trans h.1
  | fn f x =>
    exact (force_term f.down x).weaken fun p h =>
      (congrArg inc h).trans (f.down.map inc inc_strict (p ∘ x))
  | rel r x =>
    obtain ⟨r⟩ := r
    cases r
    exact (force_order (x 0) (x 1)).weaken fun _ h => inc_strict.lt_iff_lt.trans h.2

theorem compile (s : Finset (Test language.{u+1} base.{u})) :
    ∃ S : Finset (Atom base.{u}), Correct S ∧
      ∀ p, Realized S p → ∀ d ∈ s, Holds (inc ∘ p) d :=
  Enforce.finite s _ force_test

theorem real_moves (h : ∀ S : Finset (Atom base.{u}), Correct S → ∃ p, Realized S p) :
    RealMoves.{u} := by
  intro s
  obtain ⟨S,c,r⟩ := compile s
  obtain ⟨p,v⟩ := h S c
  exact ⟨p,r p v⟩

end Dissertation.Phase2.Witness.Naturals
