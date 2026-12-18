import SurrealAnalysis.Adjunction.GeneticSyntax

/-! Presentation generation charges adjunction only. Dependency paths
may stay at the same generation through arithmetic or composition.
Well-foundedness follows from the syntax tree, not strict stage descent. -/
noncomputable section
universe u
namespace Dissertation.SurdReview.Genetic
open Ordinal
variable {n : ℕ} {f : Op.{u} n}

def grade {n : ℕ} {f : Op.{u} n} (p : Presentation f) : Ordinal.{u} :=
  match p with
  | .literal _ | .coord _ => 0
  | .add a b | .sub a b | .mul a b => max (grade a) (grade b)
  | .comp g a => max (grade g) (⨆ i, grade (a i))
  | .adj a _ => max 1 (⨆ i, Order.succ (grade (a i)))

def Stage (α : Ordinal.{u}) (f : Op.{u} n) := ∃ p : Presentation f, grade p ≤ α

def generation (f : Op.{u} n) := sInf (Set.range (@grade _ f))

theorem generation_le (p : Presentation f) : generation f ≤ grade p :=
  csInf_le ⟨0,fun _ _ => Ordinal.zero_le _⟩ (Set.mem_range_self p)

theorem minimizing (h : Admitted f) : ∃ p : Presentation f, grade p = generation f :=
  csInf_mem (s := Set.range (@grade _ f)) (by obtain ⟨p⟩ := h; exact ⟨_,p,rfl⟩)

theorem stage_iff {α : Ordinal.{u}} :
    Stage α f ↔ Admitted f ∧ generation f ≤ α := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨⟨p⟩,(generation_le p).trans h⟩
  · rintro ⟨h,l⟩
    obtain ⟨p,e⟩ := minimizing h
    exact ⟨p,e.le.trans l⟩

structure Node where
  arity : ℕ
  op : Op.{u} arity
  code : Presentation op

def node (p : Presentation f) : Node.{u} := ⟨_,_,p⟩

def uses (p : Presentation f) : Set Node.{u} :=
  match p with
  | .literal _ | .coord _ => ∅
  | .add a b | .sub a b | .mul a b => {node a,node b}
  | .comp g a => insert (node g) (Set.range fun i => node (a i))
  | .adj a _ => Set.range fun i => node (a i)

def edge (j i : Node.{u}) := j ∈ uses i.code

theorem children_small (i : Node.{u}) : Small.{u} {j // edge j i} := by
  rcases i with ⟨_,_,p⟩
  change Small.{u} (uses p)
  cases p <;> simp only [uses] <;> infer_instance

theorem syntax_wf : WellFounded edge.{u} := by
  constructor
  rintro ⟨n,f,p⟩
  induction p with
  | literal | coord => exact Acc.intro _ fun j (h : j ∈ (∅ : Set Node)) => h.elim
  | add _ _ ha hb | sub _ _ ha hb | mul _ _ ha hb =>
    constructor
    intro j h
    simp only [edge,uses,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact ha
    · exact hb
  | comp _ _ hg ha =>
    constructor
    intro j h
    simp only [edge,uses,Set.mem_insert_iff,Set.mem_range] at h
    rcases h with rfl|⟨i,rfl⟩
    · exact hg
    · exact ha i
  | adj _ _ ha =>
    constructor
    rintro _ ⟨i,rfl⟩
    exact ha i

theorem grade_edge {j i : Node.{u}} (h : edge j i) : grade j.code ≤ grade i.code := by
  rcases i with ⟨_,_,p⟩
  change j ∈ uses p at h
  change _ ≤ grade p
  cases p <;> simp only [uses,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range,
    Set.mem_empty_iff_false,grade] at h ⊢
  all_goals try (rcases h with rfl|rfl; exact le_max_left _ _; exact le_max_right _ _)
  · rcases h with rfl|⟨i,rfl⟩
    · exact le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      rename_i _ _ _ _ _ a
      exact Ordinal.le_iSup (fun j => grade (a j)) i
  · obtain ⟨i,rfl⟩ := h
    exact (Order.le_succ _).trans ((Ordinal.le_iSup _ i).trans (le_max_right _ _))

theorem ancestor_grade {α : Ordinal.{u}} {roots : Set Node.{u}}
    (bound : ∀ i ∈ roots, grade i.code ≤ α) {j} (h : j ∈ ancestors edge roots) :
    grade j.code ≤ α :=
  ancestors_least edge roots {i | grade i.code ≤ α} bound
    (fun _ hi _ e => (grade_edge e).trans hi) h

theorem minimizing_ancestors (h : Admitted f) :
    ∃ p : Presentation f, grade p = generation f ∧
      ∀ j ∈ ancestors edge {node p}, Stage (generation f) j.op := by
  obtain ⟨p,e⟩ := minimizing h
  refine ⟨p,e,fun j hj => ⟨j.code,ancestor_grade ?_ hj⟩⟩
  rintro _ rfl
  exact e.le

end Dissertation.SurdReview.Genetic
