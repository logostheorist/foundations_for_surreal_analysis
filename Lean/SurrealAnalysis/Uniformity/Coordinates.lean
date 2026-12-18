import SurrealAnalysis.RecursiveBounds.Tuples

/-! B036. Cofinality for actual surreal values. A tuple presentation keeps
a pair of sets at every coordinate. No order on whole tuples is assumed. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Dissertation.B045.Address
open Dissertation.B060 (length)

structure Sides where
  L : Set Surreal.{u}
  R : Set Surreal.{u}

def Between (A : Sides.{u}) (x : Surreal.{u}) :=
  (∀ l ∈ A.L, l < x) ∧ ∀ r ∈ A.R, x < r

def Presents (A : Sides.{u}) (x : Surreal.{u}) :=
  Between A x ∧ ∀ y, Between A y → length x ≤ length y

def Dominates (B A : Sides.{u}) :=
  (∀ l ∈ A.L, ∃ b ∈ B.L, l ≤ b) ∧ ∀ r ∈ A.R, ∃ b ∈ B.R, b ≤ r

def Prior (x y : Surreal.{u}) := (word x).Prefix (word y) ∧ x ≠ y

def canonical (x : Surreal.{u}) : Sides.{u} :=
  ⟨{y | Prior y x ∧ y < x}, {y | Prior y x ∧ x < y}⟩

variable {x y : Surreal.{u}} {A B : Sides.{u}} {n : ℕ}

theorem prior_shorter (h : Prior x y) : length x < length y :=
  lt_of_le_of_ne h.1.1 (fun eq => h.2 (prefix_unique h.1 ⟨le_rfl,fun _ _ => rfl⟩ eq))

theorem canonical_presents (x : Surreal.{u}) : Presents (canonical x) x := by
  refine ⟨⟨fun _ h => h.2,fun _ h => h.2⟩,?_⟩
  intro y h
  by_contra! lt
  rcases lt_trichotomy y x with l|rfl|l
  · obtain ⟨z,hz⟩ := separator l.le
    have e : z ≠ x := fun eq => lt.not_le (eq ▸ hz.2.2 y le_rfl l.le)
    have p := min_prefix (x := x) (y := z) (Or.inl
      ⟨le_rfl,hz.2.1,fun t a => hz.2.2 t (hz.1.trans a)⟩)
    exact hz.1.not_lt (h.1 z ⟨⟨p,e⟩,hz.2.1.lt_of_ne e⟩)
  · exact lt_irrefl _ lt
  · obtain ⟨z,hz⟩ := separator l.le
    have e : z ≠ x := fun eq => lt.not_le (eq ▸ hz.2.2 y l.le le_rfl)
    have p := min_prefix (x := x) (y := z) (Or.inr
      ⟨hz.1,le_rfl,fun t a b => hz.2.2 t a (b.trans hz.2.1)⟩)
    exact hz.2.1.not_lt (h.2 z ⟨⟨p,e⟩,hz.1.lt_of_ne e.symm⟩)

theorem inverse_domination (h : Presents A x) : Dominates A (canonical x) := by
  constructor
  · intro l hl
    by_contra! bad
    exact (prior_shorter hl.1).not_le (h.2 l ⟨bad,fun r hr => hl.2.trans (h.1.2 r hr)⟩)
  · intro r hr
    by_contra! bad
    exact (prior_shorter hr.1).not_le (h.2 r ⟨fun l hl => (h.1.1 l hl).trans hr.2,bad⟩)

theorem transfer_between (d : Dominates B A) (h : Between B x) : Between A x := by
  constructor
  · intro l hl
    obtain ⟨b,hb,le⟩ := d.1 l hl
    exact le.trans_lt (h.1 b hb)
  · intro r hr
    obtain ⟨b,hb,le⟩ := d.2 r hr
    exact (h.2 b hb).trans_le le

theorem cofinal_value (p : Presents A x) (d : Dominates B A) (h : Between B x) :
    Presents B x := ⟨h,fun z hz => p.2 z (transfer_between d hz)⟩

theorem output_test : Presents A x ↔ Between A x ∧ Dominates A (canonical x) :=
  ⟨fun h => ⟨h.1,inverse_domination h⟩,fun h => cofinal_value (canonical_presents _) h.2 h.1⟩

theorem unique_value (p : Presents A x) (q : Presents A y) : x = y := by
  have aux : ∀ a b, Presents A a → Presents A b → ¬ a < b := by
    intro a b ha hb l
    obtain ⟨t,at',tb,lt⟩ := earlier_between l (le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1))
    exact lt.not_le (ha.2 t ⟨fun i hi => (ha.1.1 i hi).trans at',
      fun i hi => tb.trans (hb.1.2 i hi)⟩)
  exact le_antisymm (le_of_not_gt (aux y x q p)) (le_of_not_gt (aux x y p q))

def PresentsTuple (C : Fin n → Sides.{u}) (x : Inputs n) := ∀ i, Presents (C i) (x i)

variable {C D : Fin n → Sides.{u}} {v w : Inputs.{u} n}

theorem coordinate_transfer (p : PresentsTuple C v)
    (d : ∀ i, Dominates (D i) (C i)) (b : ∀ i, Between (D i) (v i)) :
    PresentsTuple D v := fun i => cofinal_value (p i) (d i) (b i)

theorem coordinate_equal (p : PresentsTuple C v) (q : PresentsTuple D w)
    (d : ∀ i, Dominates (D i) (C i)) (e : ∀ i, Dominates (C i) (D i)) : v = w :=
  funext fun i => unique_value (cofinal_value (p i) (d i) (transfer_between (e i) (p i).1)) (q i)

theorem projection_cut (p : PresentsTuple C v) (i : Fin n) :
    Presents (C i) (v i) ∧ Dominates (C i) (canonical (v i)) :=
  ⟨p i,inverse_domination (p i)⟩

theorem canonical_call (h : ∀ i, (word (v i)).Prefix (word (w i))) (ne : v ≠ w) :
    Shorter v w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact ⟨fun j => (h j).1,i,prior_shorter ⟨h i,hi⟩⟩

/-- The left and right slot assignments are independent, even when both
sides of one coordinate occur in a term. -/
def Assign (C : Fin n → Sides.{u}) (l r : Fin n → Prop) :=
  Slots l (fun j => (C j).L) × Slots r (fun j => (C j).R)

theorem assign_iff (l r : Fin n → Prop) :
    Nonempty (Assign C l r) ↔
      (∀ i, l i → (C i).L.Nonempty) ∧ (∀ i, r i → (C i).R.Nonempty) := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun i h => ⟨_,(a ⟨i,h⟩).property⟩,fun i h => ⟨_,(b ⟨i,h⟩).property⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨(fun i => ⟨_,(a i.val i.property).choose_spec⟩),
      (fun i => ⟨_,(b i.val i.property).choose_spec⟩)⟩

theorem assign_empty (C : Fin n → Sides.{u}) :
    ∃! _ : Assign C (fun _ => False) (fun _ => False), True := by
  obtain ⟨a⟩ := (assign_iff (C := C) (fun _ => False) (fun _ => False)).mpr
    ⟨fun _ h => h.elim,fun _ h => h.elim⟩
  exact ⟨a,trivial,fun b _ => Prod.ext ((unused_unique _).elim b.1 a.1)
    ((unused_unique _).elim b.2 a.2)⟩


def projectSlots (C : Fin n → Sides.{u}) (i : Fin n) : Sides.{u} :=
  ⟨Set.range (fun a : Assign C (· = i) (fun _ => False) => (a.1 ⟨i,rfl⟩).val),
   Set.range (fun a : Assign C (fun _ => False) (· = i) => (a.2 ⟨i,rfl⟩).val)⟩

theorem project_slots_eq (C : Fin n → Sides.{u}) (i : Fin n) : projectSlots C i = C i := by
  have l : (projectSlots C i).L = (C i).L := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact (a.1 ⟨i,rfl⟩).property
    · intro hz
      exact ⟨⟨fun j => ⟨z,j.property.symm ▸ hz⟩,fun j => j.property.elim⟩,rfl⟩
  have r : (projectSlots C i).R = (C i).R := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact (a.2 ⟨i,rfl⟩).property
    · intro hz
      exact ⟨⟨fun j => j.property.elim,fun j => ⟨z,j.property.symm ▸ hz⟩⟩,rfl⟩
  exact congrArg₂ Sides.mk l r

/-- Uniformity by output cuts composes, with each inner option family
supplied as a separate pair. This assumes the outer output test. -/
theorem compose_cuts {m : ℕ} {g : Inputs.{u} m → Surreal.{u}}
    {inner : Fin n → Sides.{u}} {out : (Fin m → Sides.{u}) → Sides.{u}}
    (F : Fin m → (Fin n → Sides.{u}) → Sides.{u})
    (h : Fin m → Inputs.{u} n → Surreal.{u}) (p : PresentsTuple inner v)
    (good : ∀ i C x, PresentsTuple C x → Presents (F i C) (h i x))
    (outer : ∀ D w, PresentsTuple D w → Presents (out D) (g w)) :
    Presents (out (fun i => F i inner)) (g (fun i => h i v)) :=
  outer _ _ (fun i => good i _ _ p)

end Dissertation.SurdReview
