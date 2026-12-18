import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Complexity
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Set structures only. No satisfaction predicate for Classes.
The minimum is indexed by a proof of existence. -/
noncomputable section
universe u v w
namespace Dissertation.Witness
open FirstOrder FirstOrder.Language

variable {A B : Type*} {L : Language.{v,w}} {b : B → Ordinal.{u}} {T : Ordinal.{u}}

def height (b : B → Ordinal.{u}) (P : B → Prop) (_ : ∃ y, P y) :=
  sInf (b '' {y | P y})

theorem attained (P : B → Prop) (h : ∃ y, P y) :
    ∃ y, P y ∧ b y = height b P h := by
  obtain ⟨a,ha⟩ := h
  exact csInf_mem (s := b '' {y | P y}) ⟨b a,a,ha,rfl⟩

theorem below (P : B → Prop) (h : ∃ y, P y) :
    height b P h < T ↔ ∃ y, P y ∧ b y < T := by
  constructor
  · intro lt
    obtain ⟨y,p,e⟩ := attained (b := b) P h
    exact ⟨y,p,e.trans_lt lt⟩
  · rintro ⟨y,p,lt⟩
    exact (csInf_le' (s := b '' {z | P z}) ⟨y,p,rfl⟩).trans_lt lt

def Whole (f : A → B) (b : B → Ordinal.{u}) (T : Ordinal.{u}) :=
  ∀ y, b y < T ↔ ∃ x, f x = y

theorem inside {f : A → B} (full : Whole f b T) (P : B → Prop) (h : ∃ y, P y) :
    height b P h < T ↔ ∃ x, P (f x) := by
  rw [below]
  constructor
  · rintro ⟨y,p,lt⟩
    obtain ⟨x,rfl⟩ := (full y).mp lt
    exact ⟨x,p⟩
  · rintro ⟨x,p⟩
    exact ⟨f x,p,(full _).mpr ⟨x,rfl⟩⟩

def tuple (b : B → Ordinal.{u}) {k : ℕ} (y : Fin k → B) :=
  ⨆ i, b (y i)

theorem tuple_whole {f : A → B} (full : Whole f b T) (pos : 0 < T) (k : ℕ) :
    Whole (fun x : Fin k → A => f ∘ x) (tuple b) T := by
  intro y
  have aux : tuple b y < T ↔ ∀ i, b (y i) < T := by
    constructor
    · intro lt i
      exact (Ordinal.le_iSup (fun j => b (y j)) i).trans_lt lt
    · intro h
      cases isEmpty_or_nonempty (Fin k) with
      | inl z =>
        rw [tuple,ciSup_of_empty]
        exact pos
      | inr z =>
        obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => b (y j))
          Finset.univ_nonempty
        exact (Ordinal.iSup_le fun j => hi j (Finset.mem_univ _)).trans_lt (h i)
  rw [aux]
  unfold Whole at full
  simp_rw [full]
  constructor
  · intro h
    choose x hx using h
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩ i
    exact ⟨x i,rfl⟩

variable [L.Structure A] [L.Structure B]

def Test (f : A ↪[L] B) (b : B → Ordinal.{u}) (T : Ordinal.{u}) :=
  ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → A),
  let P := fun y : B => φ.Realize default (Fin.snoc (f ∘ x) y : _ → B)
  ∀ h : ∃ y, P y, height b P h < T

theorem elementary_iff (f : A ↪[L] B) (full : Whole f b T) :
    Test f b T ↔ ∃ g : A ↪ₑ[L] B, ∀ x, g x = f x := by
  constructor
  · intro h
    refine ⟨f.toElementaryEmbedding ?_,fun _ => rfl⟩
    intro n φ x y hy
    exact (inside full _ ⟨y,hy⟩).mp (h n φ x ⟨y,hy⟩)
  · rintro ⟨g,eg⟩ n φ x P h
    apply (inside full _ h).mpr
    have eq : (g : A → B) = f := funext eg
    have ex := g.map_boundedFormula φ.ex default x
    rw [eq,Unique.eq_default (f ∘ (default : Empty → A)),
      BoundedFormula.realize_ex,BoundedFormula.realize_ex] at ex
    obtain ⟨a,ha⟩ := ex.mp h
    refine ⟨a,?_⟩
    have t := (g.map_boundedFormula φ default (Fin.snoc x a)).mpr ha
    rwa [eq,Unique.eq_default (f ∘ (default : Empty → A)),Fin.comp_snoc] at t

theorem ae_down (f : A ↪[L] B) (full : Whole f b T) (pos : 0 < T)
    {n k : ℕ} (φ : L.BoundedFormula (Fin n) k) (q : φ.IsQF)
    (truth : ∀ x : Fin n → B, ∃ y, φ.Realize x y)
    (small : ∀ x : Fin n → A,
      height (tuple b) (φ.Realize (f ∘ x)) (truth (f ∘ x)) < T) :
    ∀ x : Fin n → A, ∃ y, φ.Realize x y := by
  intro x
  obtain ⟨y,p⟩ := (inside (tuple_whole full pos k) _ (truth (f ∘ x))).mp (small x)
  exact ⟨y,(q.realize_embedding f).mp p⟩

/-- A uniform majorant for witnesses over smaller parameter trees.
F can reach T in the supremum. The conclusion uses strict pointwise tests. -/
theorem profile (f : A ↪[L] B) (full : Whole f b T) (lim : Ordinal.IsLimit T)
    (F : Ordinal.{u} → Ordinal.{u}) (inv : ∀ t < T, F t ≤ T)
    (bound : ∀ t < T, ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → B),
      tuple b x < t →
      ∀ h : ∃ y, φ.Realize default (Fin.snoc x y : _ → B),
        height b (fun y => φ.Realize default (Fin.snoc x y : _ → B)) h < F t) :
    ∃ g : A ↪ₑ[L] B, ∀ x, g x = f x := by
  apply (elementary_iff f full).mp
  intro n φ x P h
  have lt := (tuple_whole full lim.pos n (f ∘ x)).mpr ⟨x,rfl⟩
  have step := lim.succ_lt lt
  exact (bound _ step n φ (f ∘ x) (Order.lt_succ _) h).trans_le (inv _ step)

/- Use rules for prefixes, field operations, all ambient real roots
and the chosen functions, with a common interpretation. -/
def Closed (R : Set B → Set B) (S : Set B) :=
  ∀ D ⊆ S, R D ⊆ S

def hull (R : Set B → Set B) (U X : Set B) : Set B :=
  {y | ∀ S, S ⊆ U → X ⊆ S → Closed R S → y ∈ S}

theorem least {R : Set B → Set B} {U X : Set B} (h : Closed R U) (sub : X ⊆ U) :
    X ⊆ hull R U X ∧ hull R U X ⊆ U ∧ Closed R (hull R U X) := by
  refine ⟨fun _ hx _ _ sx _ => sx hx, fun _ hy => hy U Set.Subset.rfl sub h,?_⟩
  intro D hd y hy S su xs cs
  exact cs D (fun _ hz => hd hz S su xs cs) hy

theorem independent {R : Set B → Set B} {U V X : Set B}
    (h : Closed R U) (sub : X ⊆ U) (uv : U ⊆ V) :
    hull R U X = hull R V X := by
  have hv : hull R V X ⊆ U := fun _ hy => hy U uv sub h
  apply Set.Subset.antisymm
  · intro y hy
    apply hy _ hv
    · exact fun _ hx _ _ sx _ => sx hx
    · intro D hd z hz S sv xs cs
      exact cs D (fun _ hw => hd hw S sv xs cs) hz
  · exact fun _ hy S su => hy S (su.trans uv)

end Dissertation.Witness
