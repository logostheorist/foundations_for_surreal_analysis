import SurrealAnalysis.Ranks.Ranks

/-! B036/B060/B061. A sufficient condition on the evaluated options
of a unary recursion. Arithmetic and recursive calls are actual surreal
values. Primitive codes include all constants and ancestors used. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060
open scoped NaturalOps

variable {I : Type u}

/-- Membership has a finite derivation. Each predecessor slot used in a
derivation supplies its own earlier input. No unused side needs a witness.
Division is relational because the pinned surreal API supplies a ring. -/
inductive Value (G : I → Surreal.{u} → Surreal.{u}) (f : Surreal.{u} → Surreal.{u})
    (x : Surreal.{u}) : Surreal.{u} → Prop
  | input : Value G f x x
  | earlier {y} : length y < length x → Value G f x y
  | call {y} : length y < length x → Value G f x (f y)
  | apply (i : I) {a} : Value G f x a → Value G f x (G i a)
  | add {a b} : Value G f x a → Value G f x b → Value G f x (a+b)
  | sub {a b} : Value G f x a → Value G f x b → Value G f x (a-b)
  | mul {a b} : Value G f x a → Value G f x b → Value G f x (a*b)
  | quotient {a b z} : Value G f x a → Value G f x b → b ≠ 0 → z*b = a → Value G f x z

/-- Precisely the two multiplicative closure properties used from
van den Dries and Ehrlich, Corollary 4.9 (p. 184). -/
structure FieldBounds (T : Ordinal.{u}) : Prop where
  mul : ∀ {a b : Surreal.{u}}, length a < T → length b < T → length (a*b) < T
  div : ∀ {a b z : Surreal.{u}}, length a < T → length b < T → b ≠ 0 →
    z*b = a → length z < T

variable {G : I → Surreal.{u} → Surreal.{u}} {f : Surreal.{u} → Surreal.{u}}

theorem value_closed {x z : Surreal.{u}} {T : Ordinal.{u}} (ht : omega0 ^ T = T)
    (field : FieldBounds T) (gen : ∀ i, Preserves (G i) T)
    (hx : length x < T) (rec : ∀ y, length y < length x → length (f y) < T)
    (v : Value G f x z) : length z < T := by
  induction v with
  | input => exact hx
  | earlier l => exact l.trans hx
  | call l => exact rec _ l
  | apply i _ ha => exact gen i _ ha
  | add _ _ ha hb => exact (length_add_le _ _).trans_lt (nadd_lt_omega_fixed ht ha hb)
  | sub _ _ ha hb => exact sub_closed ht ha hb
  | mul _ _ ha hb => exact field.mul ha hb
  | quotient _ _ nz eq ha hb => exact field.div ha hb nz eq

/-- Small dependent families allow different index sets at each input,
including empty sets on either or both sides. The separator must be
realized and simplest. No assertion of uniformity is built into the type. -/
structure Options (G : I → Surreal.{u} → Surreal.{u}) (f : Surreal.{u} → Surreal.{u}) where
  L : Surreal.{u} → Type u
  R : Surreal.{u} → Type u
  left : ∀ x, L x → Surreal.{u}
  right : ∀ x, R x → Surreal.{u}
  evalL : ∀ x i, Value G f x (left x i)
  evalR : ∀ x j, Value G f x (right x j)
  lt : ∀ x i, left x i < f x
  gt : ∀ x j, f x < right x j
  simple : ∀ x t, (∀ i, left x i < t) → (∀ j, t < right x j) → length (f x) ≤ length t

theorem option_ranks (o : Options G f) {m : Ordinal.{u}}
    (field : ∀ g, FieldBounds (phi (m+1) g)) (gen : ∀ i, BVR (G i) ≤ ↑m) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑(m+1) := by
  let both := fun x => Set.range (o.left x) ∪ Set.range (o.right x)
  refine cut_ranks f m both ?_ ?_
  · intro x T h
    exact birth_of_simplest (o.left x) (o.right x) (f x)
      (fun i j => (o.lt x i).trans (o.gt x j)) (o.simple x) T
      (fun i => h _ (.inl ⟨i,rfl⟩)) (fun j => h _ (.inr ⟨j,rfl⟩))
  · intro x g hx rec z hz
    apply value_closed (height_fixed m g) (field g)
      (fun i => (uniform_iff _ _).mp (gen i) g) hx rec
    rcases hz with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact o.evalL x i
    · exact o.evalR x j

theorem option_growth (o : Options G f) {M : Ordinal.{u}}
    (field : ∀ g, FieldBounds (phi ((M+1)+1) g)) (gen : ∀ i, VR (G i) ≤ ↑M) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑((M+1)+1) := by
  apply option_ranks o field
  intro i
  rw [WithTop.coe_add,WithTop.coe_one]
  exact (bridge _).2.trans (add_le_add_right (gen i) _)

/-- Only the coordinates mentioned by a term are assigned. -/
def Slots {n : ℕ} (used : Fin n → Prop) (A : Fin n → Type u) :=
  (i : {j // used j}) → A i.val

theorem unused {n : ℕ} (A : Fin n → Type u) : Nonempty (Slots (fun _ => False) A) :=
  ⟨fun i => False.elim i.property⟩

theorem unused_unique {n : ℕ} (A : Fin n → Type u) :
    Subsingleton (Slots (fun _ => False) A) :=
  ⟨fun _ _ => funext fun i => False.elim i.property⟩

theorem missing {n : ℕ} {A : Fin n → Type u} {used : Fin n → Prop} {j : Fin n}
    (h : used j) (empty : IsEmpty (A j)) : IsEmpty (Slots used A) :=
  ⟨fun v => empty.false (v ⟨j,h⟩)⟩

def mass : ∀ {n : ℕ}, (Fin n → Surreal.{u}) → Ordinal.{u}
  | 0, _ => 0
  | _+1, x => length (x 0) ♯ mass (Fin.tail x)

def Shorter {n : ℕ} (x y : Fin n → Surreal.{u}) :=
  (∀ i, length (x i) ≤ length (y i)) ∧ ∃ i, length (x i) < length (y i)

theorem mass_small {n : ℕ} {x : Fin n → Surreal.{u}} {T : Ordinal.{u}}
    (ht : omega0 ^ T = T) (h : ∀ i, length (x i) < T) : mass x < T := by
  induction n with
  | zero =>
    rw [mass, ← ht]
    exact opow_pos _ omega0_pos
  | succ n ih =>
    rw [mass]
    exact nadd_lt_omega_fixed ht (h 0) (ih (fun i => h i.succ))

theorem mass_mono {n : ℕ} {x y : Fin n → Surreal.{u}}
    (h : ∀ i, length (x i) ≤ length (y i)) : mass x ≤ mass y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mass,mass]
    exact nadd_le_nadd (h 0) (ih (fun i => h i.succ))

theorem mass_lt {n : ℕ} {x y : Fin n → Surreal.{u}} (h : Shorter x y) :
    mass x < mass y := by
  induction n with
  | zero => exact Fin.elim0 h.2.choose
  | succ n ih =>
    obtain ⟨l,i,hi⟩ := h
    rw [mass,mass]
    cases i using Fin.cases with
    | zero => exact nadd_lt_nadd_of_lt_of_le hi (mass_mono (fun i => l i.succ))
    | succ i => exact nadd_lt_nadd_of_le_of_lt (l 0) (ih ⟨fun j => l j.succ,i,hi⟩)

theorem tuple_wf (n : ℕ) : WellFounded (@Shorter.{u} n) :=
  (InvImage.wf (@mass.{u} n) wellFounded_lt).mono (fun _ _ h => mass_lt h)

end Dissertation.SurdReview
