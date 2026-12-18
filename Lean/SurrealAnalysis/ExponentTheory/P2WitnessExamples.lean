import SurrealAnalysis.ExponentTheory.P2WitnessOrdinals

/-! §7.3. Archimedean comparisons, the signed example and the
specified instances of item (16) in the syntax of the proposal. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language Dissertation.B060 Dissertation.SurdReview Hull
open Dissertation.Phase2.Cuesta
open Dissertation.GroundDiagram
local notation "ι" => Ordinal.toSurreal

theorem common_factor {a : Surreal.{u}} (h : a ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ omegaMap (ind a) / m ≤ |a| ∧ |a| ≤ m * omegaMap (ind a) := by
  obtain ⟨⟨n,k⟩,⟨r,g⟩⟩ := ind_spec h
  have p := omega_pos (ind a)
  rw [abs_of_pos p] at k g
  let m := max n r + 1
  have m0 : 0 < m := Nat.succ_pos _
  refine ⟨m,m0,(div_le_iff₀ (Nat.cast_pos.mpr m0)).mpr ?_,k.trans ?_⟩
  · rw [mul_comm |a|]
    exact g.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((le_max_right _ _).trans (Nat.le_succ _))) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((le_max_left _ _).trans (Nat.le_succ _))) p.le

theorem doubled : ind (-(2 * omegaMap (1 : Surreal.{u}))) = 1 ∧
    omegaMap (1 : Surreal.{u}) < 2 * omegaMap 1 := by
  have p := omega_pos (1 : Surreal.{u})
  have q : omegaMap (1 : Surreal.{u}) < 2 * omegaMap 1 := by
    rw [two_mul]
    exact lt_add_of_pos_right _ p
  have l := p.trans q
  rw [ind_neg l.ne',ind_eq_iff l.ne']
  refine ⟨⟨⟨2,?_⟩,⟨1,?_⟩⟩,q⟩
  · rw [abs_of_pos p,abs_of_pos l,Nat.cast_ofNat]
  rw [abs_of_pos p,abs_of_pos l,Nat.cast_one,one_mul]
  exact q.le

theorem graph_actual {a b : Surreal.{u}} :
    Leading omegaMap a b ↔ a ≠ 0 ∧ b = ind a := by
  constructor
  · intro h
    have p := Dissertation.LeaderGraph.valid (fun _ => True) (ind_spec h.1)
    exact ⟨h.1,leading_unique h ⟨p.1,fun t => p.2 t trivial⟩⟩
  rintro ⟨h,rfl⟩
  have p := Dissertation.LeaderGraph.valid (fun _ => True) (ind_spec h)
  exact ⟨p.1,fun t => p.2 t trivial⟩

theorem all_shifts {K : Type*} [LinearOrderedField K] {w : K → K}
    (add : ∀ a b, w (a+b) = w a * w b) (pos : ∀ a, 0 < w a) {a : K}
    (h : a ≠ 0) (b : K) :
    Leading w a b ↔ ∀ r, Works w |a| (-b) r := by
  rw [← normalized add pos (abs_pos.mpr h)]
  simp only [Leading,h,ne_eq,not_false_eq_true,abs_abs,abs_eq_zero]

variable {γ : Ordinal.{u}}
theorem named_shift (E : epsField γ → epsField γ) {a : epsField γ} (h : 0 < a)
    (z : epsField γ) :
    letI := fieldOps E
    Formula.equivSentence (common (.var a) (.var z)) ∈ L.elementaryDiagram (epsField γ) ↔
      z.val = -ind a.val := by
  letI := fieldOps E
  rw [named_iff,common_iff,← normalization h]
  rfl

theorem named_comparison (E : epsField γ → epsField γ) (a z r : epsField γ) :
    letI := fieldOps E
    Formula.equivSentence (C (.var a) (.var z) (.var r)) ∈ L.elementaryDiagram (epsField γ) ↔
      compare a z r := by
  letI := fieldOps E
  rw [named_iff,C,Formula.realize_inf,run_lt,run_lt]
  rfl

variable {E g : Surreal.{u} → Surreal.{u}}
def inverseAt : L.Sentence :=
  eq (exp (om (om (neg one)))) (om one)

theorem recorded_values (h : ∀ a : Initial.{u}, length (E a.val) < eps 0)
    (o : Dissertation.GuardComparison.OrdinalCuts g) (p : PositiveCuts g)
    (rel : Dissertation.ExpDiagram.Relation E g) :
    sentence (ground (Fix one)) ∈ proposed (restrictExp h) ∧
    sentence (ground inverseAt) ∈ proposed (restrictExp h) ∧
    ∀ (a : Ordinal.{u}) (l : a < eps 0), 0 < a →
      sentence (ground (Fix (numeral a l))) ∈ proposed (restrictExp h) := by
  letI := fullOps E
  have record {σ : L.Sentence} (q : σ.IsAtomic) (k : Surreal.{u} ⊨ σ) :
      sentence (ground σ) ∈ proposed (restrictExp h) :=
    ⟨.recorded σ (.inl q) ((literals h (.inl q)).mpr k),rfl⟩
  obtain ⟨s,t⟩ := both_values o p rel
  refine ⟨record (.equal _ _) (Formula.realize_equal.mpr s),
    record (.equal _ _) (Formula.realize_equal.mpr t),?_⟩
  intro a l m
  apply record (.equal _ _)
  apply Formula.realize_equal.mpr
  change E (omegaMap (value Surreal.{u} (numeral a l))) =
    omegaMap (omegaMap (value Surreal.{u} (numeral a l)))
  rw [numeral_value E]
  have pr : 0 < ι a := by
    simpa only [Dissertation.B049.emb_zero] using Ordinal.toSurreal.strictMono m
  rw [rel _ pr,fixed_below o m l]

theorem obstruction (p : PositiveCuts g) (rel : Dissertation.ExpDiagram.Relation E g) :
    let b := ι (eps (0 : Ordinal.{u})) - 1
    1 < b ∧ (∀ a, a < eps 0 → ι a < b) ∧ b < g b ∧ omegaMap (omegaMap b) < E (omegaMap b) := by
  obtain ⟨l,h,k,lead,e⟩ := cap_obstruction rel (fun _ _ => left_bound p)
  exact ⟨l,k,h.trans (left_bound p (zero_lt_one.trans l) lead),e⟩

end Dissertation.Phase2.Witness.Omega
