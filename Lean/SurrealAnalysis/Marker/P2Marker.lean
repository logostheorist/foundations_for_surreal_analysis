import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Types
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Set-model comparison in §2.14. Use indexed parameter lists (repetitions
allowed) and transport types from models of the same complete theory.
All formulas are tested on finite sublists. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Marker
open FirstOrder FirstOrder.Language Cardinal Order
variable {L : Language.{u,u}} {M N P I J : Type u}
  [L.Structure M] [L.Structure N] [L.Structure P] {κ : Cardinal.{u}}

def Same (L : Language.{u,u}) {M N : Type u} [L.Structure M] [L.Structure N]
    (a : I → M) (b : I → N) : Prop :=
  ∀ ⦃n⦄ (φ : L.Formula (Fin n)) (i : Fin n → I), φ.Realize (b ∘ i) ↔ φ.Realize (a ∘ i)

variable {a : I → M} {b : I → N} {c : I → P}

theorem Same.symm (p : Same L a b) : Same L b a := fun _ φ i => (p φ i).symm

theorem Same.trans (p : Same L a b) (q : Same L b c) : Same L a c :=
  fun _ φ i => (q φ i).trans (p φ i)

theorem Same.reindex (p : Same L a b) (f : J → I) : Same L (a ∘ f) (b ∘ f) :=
  fun _ φ i => p φ (f ∘ i)

theorem mapped (e : M ↪ₑ[L] N) (x : I → M) : Same L x (e ∘ x) :=
  fun _ φ i => e.map_formula φ (x ∘ i)

def Extends (L : Language.{u,u}) {M N : Type u} [L.Structure M] [L.Structure N]
    (a : I → M) (b : I → N) (n : ℕ) :=
  ∀ x : Fin n → M, ∃ y : Fin n → N, Same L (Sum.elim a x) (Sum.elim b y)

def Homogeneous (L : Language.{u,u}) (M : Type u) [L.Structure M] (κ : Cardinal.{u}) :=
  ∀ ⦃I : Type u⦄, #I < κ → ∀ a b : I → M, Same L a b → Extends L a b 1

def Universal (L : Language.{u,u}) (M : Type u) [L.Structure M] (κ : Cardinal.{u}) :=
  ∀ (N : Type u) [L.Structure N] [Nonempty N], N ⊨ L.completeTheory M → #N < κ →
    Nonempty (N ↪ₑ[L] M)

def Saturated (L : Language.{u,u}) (M : Type u) [L.Structure M] (κ : Cardinal.{u}) :=
  ∀ (N : Type u) [L.Structure N] [Nonempty N], N ⊨ L.completeTheory M →
    ∀ ⦃I : Type u⦄, #I < κ → ∀ (a : I → N) (b : I → M), Same L a b → ∀ n, Extends L a b n

theorem finite (h : Homogeneous L M κ) (inf : ℵ₀ ≤ κ) (k : #I < κ)
    (a b : I → M) (p : Same L a b) (n : ℕ) : Extends L a b n := by
  induction n with
  | zero =>
    intro x
    refine ⟨x,?_⟩
    let f : I ⊕ Fin 0 → I := Sum.elim id Fin.elim0
    have e (z : I → M) : Sum.elim z x = z ∘ f := by
      funext i
      cases i with
      | inl => rfl
      | inr i => exact Fin.elim0 i
    rw [e,e]
    exact p.reindex f
  | succ n ih =>
    intro x
    obtain ⟨y,q⟩ := ih (fun i => x i.castSucc)
    have l : #(I ⊕ Fin n) < κ := by
      simp only [mk_sum,mk_fin,lift_uzero,lift_natCast]
      exact add_lt_of_lt inf k ((nat_lt_aleph0 _).trans_le inf)
    obtain ⟨z,r⟩ := h l _ _ q (fun _ => x (Fin.last n))
    let f : I ⊕ Fin (n+1) → (I ⊕ Fin n) ⊕ Fin 1 :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (.inr 0) (Sum.inl ∘ Sum.inr))
    refine ⟨Fin.snoc y (z 0),?_⟩
    have e := r.reindex f
    convert e using 1 <;> funext i <;> cases i with
    | inl => rfl
    | inr i => cases i using Fin.lastCases <;> simp [f,Function.comp_def]

theorem homogeneous [Nonempty M] (h : Saturated L M κ) : Homogeneous L M κ :=
  fun _ k a b p => h M model_completeTheory k a b p 1

theorem empty_agreement [N ⊨ L.completeTheory M] (x : I → N) (y : I → M)
    {n : ℕ} (φ : L.Formula (Fin n)) (i : Fin n → I) [IsEmpty (Fin n)] :
    φ.Realize (y ∘ i) ↔ φ.Realize (x ∘ i) := by
  have h := (realize_iff_of_model_completeTheory M N (φ.relabel isEmptyElim)).symm
  unfold Sentence.Realize at h
  rw [Formula.realize_relabel,Formula.realize_relabel] at h
  convert h using 2

section Build
variable [Nonempty M] [Nonempty N] [N ⊨ L.completeTheory M]
  [LinearOrder I] [WellFoundedLT I]

def push (L : Language.{u,u}) {N M : Type u} [L.Structure N] [L.Structure M]
    [Nonempty M] (x : I → N) (i : I) (y : Set.Iio i → M) : M := by
  classical
  let p := fun z : M => Same L (Sum.elim (fun j : Set.Iio i => x j) (fun _ : Fin 1 => x i))
    (Sum.elim y (fun _ => z))
  exact if h : ∃ z, p z then h.choose else Classical.arbitrary _

def build (L : Language.{u,u}) {N M : Type u} [L.Structure N] [L.Structure M]
    [Nonempty M] (x : I → N) : I → M :=
  wellFounded_lt.fix fun i f => push L x i (fun j => f j j.property)

theorem build_same (h : Saturated L M κ) (k : ∀ i : I, #(Set.Iio i) < κ)
    (x : I → N) : Same L x (build L x : I → M) := by
  let y : I → M := build L x
  have step (i : I) : Same L
      (Sum.elim (fun j : Set.Iio i => x j) (fun _ : Fin 1 => x i))
      (Sum.elim (fun j => y j.val) (fun _ => y i)) := by
    induction i using WellFoundedLT.induction
    next i ih =>
      have p : Same L (fun j : Set.Iio i => x j) (fun j => y j.val) := by
        intro n φ t
        cases isEmpty_or_nonempty (Fin n) with
        | inl e => exact empty_agreement _ _ φ t
        | inr e =>
          obtain ⟨r,_,m⟩ := Finset.exists_max_image Finset.univ (fun a => (t a).val)
            Finset.univ_nonempty
          let f : Fin n → Set.Iio (t r).val ⊕ Fin 1 := fun a =>
            if l : (t a).val < (t r).val then .inl ⟨_,l⟩ else .inr 0
          have eq {D : Type u} (d : I → D) :
              (fun j : Set.Iio i => d j.val) ∘ t =
              Sum.elim (fun j : Set.Iio (t r).val => d j.val) (fun _ : Fin 1 => d (t r)) ∘ f := by
            funext a
            simp only [Function.comp_apply,f]
            split
            · rfl
            next l => exact congrArg d ((m a (Finset.mem_univ _)).antisymm (le_of_not_gt l))
          rw [eq,eq]
          exact ih _ (t r).property φ f
      obtain ⟨z,q⟩ := h N inferInstance (k i) _ _ p 1 (fun _ => x i)
      have val : y i = push L x i (fun j => y j.val) := WellFounded.fix_eq _ _ _
      rw [val]
      unfold push
      dsimp only
      split
      next e => exact e.choose_spec
      next e =>
        exfalso
        apply e
        refine ⟨z 0,?_⟩
        convert q using 2
        exact funext fun j => congrArg z (Subsingleton.elim _ _)
  intro n φ t
  cases isEmpty_or_nonempty (Fin n) with
  | inl e => exact empty_agreement _ _ φ t
  | inr e =>
    obtain ⟨r,_,m⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    let f : Fin n → Set.Iio (t r) ⊕ Fin 1 := fun a =>
      if l : t a < t r then .inl ⟨_,l⟩ else .inr 0
    have eq {D : Type u} (d : I → D) :
        d ∘ t = Sum.elim (fun j : Set.Iio (t r) => d j.val) (fun _ : Fin 1 => d (t r)) ∘ f := by
      funext a
      simp only [Function.comp_apply,f]
      split
      · rfl
      next l => exact congrArg d ((m a (Finset.mem_univ _)).antisymm (le_of_not_gt l))
    rw [eq,eq]
    exact step _ φ f
end Build

theorem universal [Nonempty M] (h : Saturated L M κ) : Universal L M (succ κ) := by
  intro N inst ne model bound
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType (#N))
  let y : (#N).ord.toType → M := build L e
  have a : Same L e y := build_same h
    (fun i => (mk_Iio_ord_toType i).trans_le (lt_succ_iff.mp bound)) e
  refine ⟨⟨y ∘ e.symm,?_⟩⟩
  intro n φ x
  simpa [Function.comp_def] using a φ (e.symm ∘ x)

theorem small_copy [Nonempty N] [N ⊨ L.completeTheory M]
    (h : Universal L M κ) (x : I → N) (cnt : L.card ≤ ℵ₀)
    (k : max ℵ₀ (#I) < κ) : ∃ y : I → M, Same L x y := by
  let μ := max ℵ₀ (#I)
  by_cases b : μ ≤ #N
  · obtain ⟨S,sub,size⟩ := L.exists_elementarySubstructure_card_eq
      (Set.range x) μ (le_max_left _ _)
      (by simpa only [lift_id] using (mk_range_le (f := x)).trans (le_max_right ℵ₀ (#I)))
      (by simpa only [lift_id] using cnt.trans (le_max_left ℵ₀ (#I))) (by simpa using b)
    have ne : Nonempty S := by
      have l : ℵ₀ ≤ #S := (show ℵ₀ ≤ μ from le_max_left _ _).trans_eq (by simpa using size.symm)
      by_contra! e
      letI := not_nonempty_iff.mp e
      simp at l
      exact aleph0_pos.ne' l
    obtain ⟨e⟩ := h S ((S.subtype.theory_model_iff _).mpr inferInstance)
      ((show #S = μ by simpa using size).trans_lt k)
    let z : I → S := fun i => ⟨x i,sub (Set.mem_range_self _)⟩
    exact ⟨_,(mapped S.subtype z).symm.trans (mapped e z)⟩
  obtain ⟨e⟩ := h N inferInstance ((lt_of_not_ge b).trans k)
  exact ⟨_,mapped e x⟩

theorem converse (cnt : L.card ≤ ℵ₀) (inf : ℵ₀ ≤ κ)
    (h : Homogeneous L M κ) {μ : Cardinal.{u}} (univ : Universal L M μ)
    (enough : ∀ c < κ, max ℵ₀ c < μ) : Saturated L M κ := by
  intro N _ _ _ I k a b p n x
  have small : #(I ⊕ Fin n) < κ := by
    simp only [mk_sum,mk_fin,lift_uzero,lift_natCast]
    exact add_lt_of_lt inf k ((nat_lt_aleph0 _).trans_le inf)
  obtain ⟨z,q⟩ := small_copy univ (Sum.elim a x) cnt (enough _ small)
  have u : Same L a (z ∘ Sum.inl) := q.reindex Sum.inl
  obtain ⟨y,r⟩ := finite h inf k _ _ (u.symm.trans p) n (z ∘ Sum.inr)
  have split : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i
    cases i <;> rfl
  rw [split] at r
  exact ⟨y,q.trans r⟩

theorem marker [Nonempty M] (cnt : L.card ≤ ℵ₀) (inf : ℵ₀ ≤ κ) :
    Saturated L M κ ↔ Homogeneous L M κ ∧ Universal L M (succ κ) :=
  ⟨fun h => ⟨homogeneous h,universal h⟩,fun h => converse cnt inf h.1 h.2
    (fun _ k => lt_succ_iff.mpr (max_le inf k.le))⟩

theorem uncountable [Nonempty M] (cnt : L.card ≤ ℵ₀) (inf : ℵ₀ < κ) :
    Saturated L M κ ↔ Homogeneous L M κ ∧ Universal L M κ := by
  refine ⟨fun h => ⟨homogeneous h,?_⟩,fun h => converse cnt inf.le h.1 h.2
    (fun _ k => max_lt inf k)⟩
  intro N _ _ m k
  exact universal h N m (k.trans (lt_succ _))

end Dissertation.Phase2.Marker
