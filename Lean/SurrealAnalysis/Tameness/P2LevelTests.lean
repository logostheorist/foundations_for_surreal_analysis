import SurrealAnalysis.Tameness.Extended
import SurrealAnalysis.Tameness.StrictPartition
import SurrealAnalysis.Ranks.AdditiveRank

/-! §5.2. The completion enters through an order embedding. Both signs
are chosen separately, and the constant exception concerns the whole slice. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.LevelTests
open Dissertation.SurdReview Dissertation.B025 Dissertation.B060 Dissertation.Selectors
variable {K : Type u} [LinearOrder K] {E : Type v} [LinearOrder E] {P : Type w}

def Constant (f : K → K) := ∀ x y, f x = f y

def SignOn (f : K → K) (c : K) (s : Set K) :=
  (∀ x ∈ s, c < f x) ∨ ∀ x ∈ s, f x < c

def Tame (e : K ↪o E) (f : P → K → K) :=
  ∀ d, Constant (f d) ∨ ∀ z ∉ Set.range e, ∀ c, ∃ a b,
    e a < z ∧ z < e b ∧ SignOn (f d) c {x | a < x ∧ e x < z} ∧
    SignOn (f d) c {x | z < e x ∧ x < b}

def Strong (e : K ↪o E) (f : P → K → K) :=
  ∀ d, Constant (f d) ∨ ∀ a b : K, a < b → ∀ c, ∃ (m : ℕ) (p : ℕ → E),
    p 0 = e a ∧ p m = e b ∧ ∀ i < m, p i < p (i+1) ∧
      SignOn (f d) c {x | p i < e x ∧ e x < p (i+1)}

variable {A : Set Surreal.{u}}

theorem obstruction (e : A ↪o E) (f : Unit → A → A)
    (eq : ∀ x, (f () x).val = step x)
    (bad : ∃ a b d, a < b ∧ ¬ StrictTest e step a b d) : ¬ Strong e f := by
  obtain ⟨a,b,d,l,h⟩ := bad
  intro t
  apply h
  rcases t () with k|g
  · left
    intro x y _ _ _ _
    rw [← eq,← eq,k x y]
  obtain ⟨m,p,r,s,u⟩ := g a b l d
  refine .inr ⟨m,p,r,s,fun i hi => ⟨(u i hi).1,?_⟩⟩
  rcases (u i hi).2 with q|q
  · left
    intro x j k
    rw [← eq]
    exact q x ⟨j,k⟩
  right
  intro x j k
  rw [← eq]
  exact q x ⟨j,k⟩

def stage (T : Ordinal.{u}) : Set Surreal.{u} := {x | length x < T}

theorem tree_step (g : Ordinal.{u}) (e : stage (eps g) ↪o E)
    (f : Unit → stage (eps g) → stage (eps g)) (eq : ∀ x, (f () x).val = step x) :
    ¬ Strong e f := by
  obtain ⟨a,b,d,_,_,_,l,h⟩ := tree_failure g e.strictMono
  exact obstruction e f eq ⟨a,b,d,l,h⟩

theorem full_step (e : ↥(Set.univ : Set Surreal.{u}) ↪o E) :
    ¬ Strong e (fun _ : Unit => fun x => ⟨step x,Set.mem_univ _⟩) := by
  obtain ⟨a,b,d,_,_,_,l,h⟩ := ambient_failure e.strictMono
  exact obstruction e _ (fun _ => rfl) ⟨a,b,d,l,h⟩

def level (f : K → K) (a b c : K) (upper : Bool) :=
  {x | a < x ∧ x < b ∧ (if upper then c ≤ f x else f x ≤ c)}

def HasEnds (X : Set K) := X = ∅ ∨ ((∃ s, IsLUB X s) ∧ ∃ t, IsGLB X t)

def SupProperty (f : P → K → K) :=
  ∀ d a b, a < b → ∀ c side, HasEnds (level (f d) a b c side)

variable {H : Ordinal.{u} → Ordinal.{u}} (X : Set Surreal.{u})

theorem birthdays (T : Ordinal.{u}) : length (S X T) = T ∧ length (M X T) = T := by
  exact ⟨(mark_spec T (under_lower X T)).1,
    (length_neg _).trans (mark_spec T (under_lower (reflected X) T)).1⟩

theorem later {T U : Ordinal.{u}} (l : T < U) :
    S X T ∈ stage U \ stage T ∧ M X T ∈ stage U \ stage T := by
  simp only [Set.mem_diff,stage,Set.mem_setOf_eq,(birthdays X T).1,(birthdays X T).2,
    l,lt_self_iff_false,not_false_eq_true,and_self]

theorem cover (h : Final H) (x : Surreal.{u}) : ∃ i, x ∈ stage (H i) := by
  obtain ⟨i,p⟩ := h (Order.succ (length x))
  exact ⟨i,(Order.lt_succ _).trans_le (p i le_rfl)⟩

theorem stable_sup (h : Final H) (inc : Monotone H) (i : Ordinal.{u}) (s : Surreal.{u})
    (p : ∀ j ≥ i, Endpoints.LocalSup (stage (H j)) X s) : IsLUB X s :=
  Endpoints.eventual (fun j => stage (H j)) (fun _ _ l _ a => lt_of_lt_of_le a (inc l))
    (cover h) i p

theorem stable_inf (h : Final H) (inc : Monotone H) (i : Ordinal.{u}) (s : Surreal.{u})
    (p : ∀ j ≥ i, s ∈ stage (H j) ∧ s ∈ lowerBounds (stage (H j) ∩ X) ∧
      ∀ t ∈ stage (H j), t ∈ lowerBounds (stage (H j) ∩ X) → t ≤ s) : IsGLB X s :=
  Endpoints.eventual (K := OrderDual Surreal.{u}) (X := X) (a := s)
    (fun j => stage (H j)) (fun _ _ l _ a => lt_of_lt_of_le a (inc l)) (cover h) i p

theorem criterion (h : Final H) (f : P → Surreal.{u} → Surreal.{u}) :
    SupProperty f ↔ ∀ d a b, a < b → ∀ c side,
      Converges (fun j => S (level (f d) a b c side) (H j)) ∧
      Converges (fun j => M (level (f d) a b c side) (H j)) := by
  unfold SupProperty
  have test (d : P) (a b c : Surreal.{u}) (side : Bool) :=
    (extended (X := level (f d) a b c side) h ⟨a,fun _ hx => hx.1.le⟩ ⟨b,fun _ hx => hx.2.1.le⟩).symm
  exact ⟨fun p d a b l c s => (test d a b c s).mp (p d a b l c s),
    fun p d a b l c s => (test d a b c s).mpr (p d a b l c s)⟩

theorem uniform_trace (h : Final H) (g : Ordinal.{u}) :
    ∃ d > g, ∀ j ≥ d,
      (stage (H j) ∩ {t | under X (H j) t}) ∩ stage (H g) =
        {t ∈ stage (H g) | ∃ x ∈ X, t < x} := by
  obtain ⟨B,l,k⟩ := uniform_stage X (H g)
  obtain ⟨i,p⟩ := h B
  refine ⟨max (Order.succ g) i,(Order.lt_succ _).trans_le (le_max_left _ _),?_⟩
  intro j hj
  have b := p j ((le_max_right _ _).trans hj)
  ext t
  exact ⟨fun q => ⟨q.2,(k _ b t q.2).mp q.1.2⟩,fun q =>
    ⟨⟨lt_of_lt_of_le q.1 (l.trans b),(k _ b t q.1).mpr q.2⟩,q.1⟩⟩

def restricted (g : Ordinal.{u}) (_ : Unit) (x : stage (eps g)) : stage (eps g) :=
  ⟨step x,by
    have z := (uniform_iff step.{u} 0).mp step_ranks.2.le g x.val
    rw [zero_add] at z
    exact z x.property⟩

theorem restricted_failure (g : Ordinal.{u}) (e : stage (eps g) ↪o E) :
    ¬ Strong e (restricted g) := tree_step g e _ (fun _ => rfl)

end Dissertation.Phase2.LevelTests
