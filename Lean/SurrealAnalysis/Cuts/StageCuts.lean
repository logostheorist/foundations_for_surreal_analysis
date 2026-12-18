/- Exploratory lemmas. A is the ambient type at a fixed universe.
   No assumption that a stage is elementary or Dedekind complete. -/
universe u v w
namespace StageCuts
variable {A : Type u} {I : Type v} {B : Type w}

structure Family (K : I → A → Prop) (B : Type w) where
  atStage : (i : I) → {x // K i x} → B
  cover : ∀ x, ∃ i, K i x
  agree : ∀ i j x (hi : K i x) (hj : K j x),
    atStage i ⟨x, hi⟩ = atStage j ⟨x, hj⟩

variable {K : I → A → Prop}
noncomputable def glue (f : Family K B) (x : A) : B :=
  f.atStage (Classical.choose (f.cover x)) ⟨x, Classical.choose_spec (f.cover x)⟩

theorem restrict_glue (f : Family K B) (i : I) (x : A) (hx : K i x) :
    glue f x = f.atStage i ⟨x,hx⟩ :=
  f.agree _ i x (Classical.choose_spec (f.cover x)) hx

theorem unique (f : Family K B) (g : A → B)
    (h : ∀ i x (hx : K i x), g x = f.atStage i ⟨x,hx⟩) : g = glue f := by
  funext x
  obtain ⟨i,hi⟩ := f.cover x
  exact (h i x hi).trans (restrict_glue f i x hi).symm

structure Sides (A : Type u) where
  left : A → Prop
  right : A → Prop

def Between (c : Sides A) (x : A) := ¬ c.left x ∧ ¬ c.right x
def Exhaustive (c : Sides A) := ∀ x, c.left x ∨ c.right x

theorem exhaustion (c : Sides A) : Exhaustive c ↔ ¬ ∃ x, Between c x := by
  constructor
  · rintro h ⟨x,l,r⟩
    exact (h x).elim l r
  · intro h x
    by_cases l : c.left x
    · exact Or.inl l
    · exact Or.inr (Classical.byContradiction fun r => h ⟨x,l,r⟩)

theorem realized_not_exhaustive {c : Sides A} {a : A} (h : Between c a) :
    ¬ Exhaustive c := fun e => (exhaustion c).mp e ⟨a,h⟩

def Same (c d : Sides A) :=
  (∀ x, c.left x ↔ d.left x) ∧ (∀ x, c.right x ↔ d.right x)

theorem descend {c d : Sides A} (h : Same c d) (op : Sides A → B) :
    op c = op d := by
  have l := funext fun x => propext (h.1 x)
  have r := funext fun x => propext (h.2 x)
  cases c
  cases d
  cases l
  cases r
  rfl

variable [LT A]
def Lower (X : A → Prop) (t : A) := ∃ x, X x ∧ t < x

theorem lower_union (X : A → Prop) (cover : ∀ x, ∃ i, K i x) (t : A) :
    Lower X t ↔ ∃ i, Lower (fun x => K i x ∧ X x) t := by
  constructor
  · rintro ⟨x,hx,lt⟩
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,x,⟨hi,hx⟩,lt⟩
  · rintro ⟨_,x,⟨_,hx⟩,lt⟩
    exact ⟨x,hx,lt⟩

theorem trace_exact (X U V : A → Prop) (inc : ∀ x, U x → V x) :
    (∀ t, U t → (Lower (fun x => U x ∧ X x) t ↔ Lower (fun x => V x ∧ X x) t)) ↔
    (∀ t, U t → Lower (fun x => V x ∧ X x) t → Lower (fun x => U x ∧ X x) t) := by
  constructor
  · exact fun h t ht => (h t ht).mpr
  · intro h t ht
    refine ⟨?_, h t ht⟩
    rintro ⟨x,⟨hu,hx⟩,lt⟩
    exact ⟨x,⟨inc x hu,hx⟩,lt⟩

theorem stabilizes [LE I] (X : A → Prop) (cover : ∀ x, ∃ i, K i x)
    (mono : ∀ i j, i ≤ j → ∀ x, K i x → K j x)
    (common : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (t : A) :
    ∃ i, ∀ j, i ≤ j → K j t ∧
      (Lower (fun x => K j x ∧ X x) t ↔ Lower X t) := by
  obtain ⟨a,ha⟩ := cover t
  by_cases h : Lower X t
  · obtain ⟨x,hx,lt⟩ := h
    obtain ⟨b,hb⟩ := cover x
    obtain ⟨i,ai,bi⟩ := common a b
    exact ⟨i,fun j ij => ⟨mono i j ij t (mono a i ai t ha),
      fun _ => ⟨x,hx,lt⟩, fun _ => ⟨x,⟨mono i j ij x (mono b i bi x hb),hx⟩,lt⟩⟩⟩
  · refine ⟨a,fun j aj => ⟨mono a j aj t ha,?_,fun p => (h p).elim⟩⟩
    rintro ⟨x,⟨_,hx⟩,lt⟩
    exact ⟨x,hx,lt⟩
end StageCuts
