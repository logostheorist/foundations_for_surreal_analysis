import SurrealAnalysis.Witnesses.WitnessHeights

/-! Addendum 10. Matrices in a set language, with finite parameter
and witness tuples. Both blocks may be empty. All suprema here are
external ordinals, bounded by the ambient height. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness

structure Matrix (L : Language.{v,w}) where
  params : ℕ
  outputs : ℕ
  formula : L.Formula (Fin params ⊕ Fin outputs)

variable {L : Language.{v,w}} {B : Type*} {k : ℕ} {U T t : Ordinal.{u}}

def Ceiling (b : B → Ordinal.{u}) (U : Ordinal) := 0 < U ∧ ∀ y, b y < U

theorem tuple_lt {b : B → Ordinal.{u}} {x : Fin k → B} (t0 : 0 < T) :
    tuple b x < T ↔ ∀ i, b (x i) < T := by
  constructor
  · exact fun h i => (Ordinal.le_iSup (fun j => b (x j)) i).trans_lt h
  · intro h
    cases isEmpty_or_nonempty (Fin k) with
    | inl e =>
      rw [tuple,ciSup_of_empty]
      exact t0
    | inr e =>
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => b (x j))
        Finset.univ_nonempty
      exact (Ordinal.iSup_le fun j => hi j (Finset.mem_univ _)).trans_lt (h i)

theorem tuple_zero (b : B → Ordinal.{u}) (x : Fin 0 → B) : tuple b x = 0 := by
  rw [tuple,ciSup_of_empty]
  rfl

theorem tuple_one (b : B → Ordinal.{u}) (x : Fin 1 → B) : tuple b x = b (x 0) :=
  le_antisymm (Ordinal.iSup_le fun i => by rw [Subsingleton.elim i 0])
    (Ordinal.le_iSup (fun j => b (x j)) 0)

variable [L.Structure B] {b : B → Ordinal.{u}} {Δ : Set (Matrix L)}

def Sat (q : Matrix L) (x : Fin q.params → B) (y : Fin q.outputs → B) :=
  q.formula.Realize (Sum.elim x y)

def least (b : B → Ordinal.{u}) (q : Matrix L) (x : Fin q.params → B)
    (h : ∃ y, Sat q x y) := height (tuple b) (Sat q x) h

theorem least_spec {q : Matrix L} {x : Fin q.params → B} (h : ∃ y, Sat q x y) :
    IsLeast (tuple b '' {y | Sat q x y}) (least b q x h) := by
  obtain ⟨y,p,e⟩ := attained (b := tuple b) (Sat q x) h
  exact ⟨⟨y,p,e⟩,fun _ hy => csInf_le' hy⟩

theorem least_below {q : Matrix L} {x : Fin q.params → B} (h : ∃ y, Sat q x y) :
    least b q x h < T ↔ ∃ y, Sat q x y ∧ tuple b y < T :=
  below _ _

theorem Ceiling.least_lt (c : Ceiling b U) {q : Matrix L}
    {x : Fin q.params → B} (h : ∃ y, Sat q x y) : least b q x h < U := by
  obtain ⟨y,p⟩ := h
  exact (least_below _).mpr ⟨y,p,(tuple_lt c.1).mpr (fun _ => c.2 _)⟩

def entries (b : B → Ordinal.{u}) (Δ : Set (Matrix L)) (t : Ordinal.{u}) :=
  {a : Ordinal.{u} | ∃ q ∈ Δ, ∃ x : Fin q.params → B, tuple b x < t ∧
    ∃ h : ∃ y, Sat q x y, a = Order.succ (least b q x h)}

def profile (b : B → Ordinal.{u}) (Δ : Set (Matrix L)) (t : Ordinal.{u}) :=
  sSup (entries b Δ t)

theorem Ceiling.upper (c : Ceiling b U) : U ∈ upperBounds (entries b Δ t) := by
  rintro _ ⟨q,_,x,_,h,rfl⟩
  exact Order.succ_le_iff.mpr (c.least_lt h)

theorem Ceiling.bound (c : Ceiling b U) (Δ : Set (Matrix L)) (t : Ordinal.{u}) :
    profile b Δ t ≤ U := csSup_le' c.upper

theorem profile_empty (b : B → Ordinal.{u}) (t : Ordinal.{u}) :
    profile b (∅ : Set (Matrix L)) t = 0 := by
  apply le_antisymm _ (Ordinal.zero_le _)
  exact csSup_le' (fun _ ⟨_,h,_⟩ => False.elim h)

theorem profile_iff (c : Ceiling b U) :
    profile b Δ t ≤ T ↔
    ∀ q ∈ Δ, ∀ x : Fin q.params → B, tuple b x < t →
      ∀ h : ∃ y, Sat q x y, least b q x h < T := by
  constructor
  · intro v q hq x l h
    apply Order.succ_le_iff.mp
    exact (le_csSup ⟨U,c.upper⟩ ⟨q,hq,x,l,h,rfl⟩).trans v
  · intro v
    apply csSup_le'
    rintro _ ⟨q,hq,x,l,h,rfl⟩
    exact Order.succ_le_iff.mpr (v q hq x l h)

theorem profile_mono (c : Ceiling b U) (Δ : Set (Matrix L)) :
    Monotone (profile b Δ) := by
  intro s t h
  exact (profile_iff c).mpr fun q hq x l => (profile_iff c).mp le_rfl q hq x (l.trans_le h)

theorem profile_limit (c : Ceiling b U) (h : Ordinal.IsLimit T) :
    profile b Δ T ≤ T ↔ ∀ t < T, profile b Δ t ≤ T := by
  refine ⟨fun a _ t => (profile_mono c Δ t.le).trans a,fun a => ?_⟩
  apply (profile_iff c).mpr
  intro q hq x l
  exact (profile_iff c).mp (a _ (h.succ_lt l)) q hq x (Order.lt_succ _)

end Dissertation.Phase2.Witness
