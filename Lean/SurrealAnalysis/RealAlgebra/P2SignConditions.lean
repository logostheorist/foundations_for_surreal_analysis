import SurrealAnalysis.RealAlgebra.P2RealIdeals

/-! §2.13. Polynomial sign conditions over a specified coefficient
embedding. The finite sums in the generated cone are ordinary lists. -/
noncomputable section
namespace Dissertation.Positiv
open MvPolynomial
variable {k K : Type*} [LinearOrderedField k] [LinearOrderedField K] {n : ℕ}

def nonnegativeOn (j : k →+* K) (X : Set (Fin n → K)) : Subsemiring (Poly n k) where
  carrier := {p | ∀ x ∈ X, 0 ≤ eval₂Hom j x p}
  zero_mem' := fun _ _ => (map_zero _).symm.le
  one_mem' := fun _ _ => zero_le_one.trans_eq (map_one _).symm
  add_mem' := by
    intro a b ha hb x h
    rw [map_add]
    exact add_nonneg (ha x h) (hb x h)
  mul_mem' := by
    intro a b ha hb x h
    rw [map_mul]
    exact mul_nonneg (ha x h) (hb x h)

def IsCone (P : Set (Poly n k)) :=
  (∀ a ∈ P, ∀ b ∈ P, a+b ∈ P) ∧ (∀ a ∈ P, ∀ b ∈ P, a*b ∈ P) ∧ ∀ a, a^2 ∈ P

def ProperCone (P : Set (Poly n k)) := IsCone P ∧ -1 ∉ P

theorem point_cone (j : k →+* K) (X : Set (Fin n → K)) :
    IsCone (nonnegativeOn j X : Set (Poly n k)) := by
  refine ⟨fun _ a _ b => (nonnegativeOn j X).add_mem a b,
    fun _ a _ b => (nonnegativeOn j X).mul_mem a b,?_⟩
  intro a x _
  rw [map_pow]
  exact sq_nonneg _

theorem least_cone {F P : Set (Poly n k)} (h : IsCone P) (s : F ⊆ P) :
    (cone F : Set (Poly n k)) ⊆ P := by
  intro a ha
  change a ∈ Subsemiring.closure _ at ha
  induction ha using Subsemiring.closure_induction with
  | mem x hx =>
    rcases hx with t|⟨p,rfl⟩
    · exact s t
    exact h.2.2 p
  | zero => simpa using h.2.2 0
  | one => simpa using h.2.2 1
  | add _ _ _ _ a b => exact h.1 _ a _ b
  | mul _ _ _ _ a b => exact h.2.1 _ a _ b

def products (F : Set (Poly n k)) :=
  {t | ∃ s g : Poly n k, IsSumSq s ∧ g ∈ Submonoid.closure F ∧ t = s*g}

def sums (F : Set (Poly n k)) := {t | ∃ l : List (Poly n k), (∀ p ∈ l, p ∈ products F) ∧ t = l.sum}

theorem sums_add {F : Set (Poly n k)} {a b} (ha : a ∈ sums F) (hb : b ∈ sums F) :
    a+b ∈ sums F := by
  obtain ⟨l,u,rfl⟩ := ha
  obtain ⟨m,v,rfl⟩ := hb
  exact ⟨l++m,fun p h => (List.mem_append.mp h).elim (u p) (v p),List.sum_append.symm⟩

theorem one_term {F : Set (Poly n k)} {a} (h : a ∈ products F) : a ∈ sums F :=
  ⟨[a],by simpa using h,by simp⟩

theorem sums_mul {F : Set (Poly n k)} {a b} (ha : a ∈ sums F) (hb : b ∈ sums F) :
    a*b ∈ sums F := by
  have zero : (0 : Poly n k) ∈ sums F := ⟨[],by simp,rfl⟩
  obtain ⟨l,u,rfl⟩ := ha
  induction l with
  | nil => simpa using zero
  | cons a l ih =>
    rw [List.sum_cons,add_mul]
    refine sums_add ?_ (ih (fun p h => u p (List.mem_cons_of_mem _ h)))
    obtain ⟨s,g,hs,hg,rfl⟩ := u a (List.mem_cons_self _ _)
    obtain ⟨m,v,rfl⟩ := hb
    clear ih
    induction m with
    | nil => simpa using zero
    | cons b m im =>
      rw [List.sum_cons,mul_add]
      refine sums_add (one_term ?_) (im (fun p h => v p (List.mem_cons_of_mem _ h)))
      obtain ⟨t,d,ht,hd,rfl⟩ := v b (List.mem_cons_self _ _)
      exact ⟨_,_,sos_mul hs ht,(Submonoid.closure F).mul_mem hg hd,mul_mul_mul_comm _ _ _ _⟩

theorem cone_formula (F : Set (Poly n k)) : (cone F : Set (Poly n k)) = sums F := by
  have square (a : Poly n k) : IsSumSq (a^2) := by
    simpa [pow_two] using IsSumSq.sq_add a 0 .zero
  apply Set.Subset.antisymm
  · apply least_cone
    · exact ⟨fun _ a _ b => sums_add a b,fun _ a _ b => sums_mul a b,
        fun a => one_term ⟨_,_,square a,(Submonoid.closure F).one_mem,(mul_one _).symm⟩⟩
    intro a ha
    exact one_term ⟨1,a,by simpa using square 1,Submonoid.subset_closure ha,(one_mul _).symm⟩
  rintro _ ⟨l,u,rfl⟩
  induction l with
  | nil => exact (cone F).zero_mem
  | cons p l ih =>
    refine (cone F).add_mem ?_ (ih fun q h => u q (List.mem_cons_of_mem _ h))
    obtain ⟨s,g,hs,hg,rfl⟩ := u p (List.mem_cons_self _ _)
    apply (cone F).mul_mem
    · clear u
      induction hs with
      | zero => exact (cone F).zero_mem
      | sq_add x _ _ a =>
        apply (cone F).add_mem _ a
        exact Subsemiring.subset_closure (show x*x ∈ {p | p ∈ F ∨ ∃ t, p = t^2}
          from .inr ⟨x,(pow_two x).symm⟩)
    have inc : Submonoid.closure F ≤ (cone F).toSubmonoid := by
      apply Submonoid.closure_le.mpr
      exact fun p h => Subsemiring.subset_closure (show p ∈ {q | q ∈ F ∨ ∃ t, q = t^2} from .inl h)
    exact inc hg

inductive Semialgebraic (j : k →+* K) : Set (Fin n → K) → Prop
  | lt (p : Poly n k) : Semialgebraic j {x | eval₂Hom j x p < 0}
  | eq (p : Poly n k) : Semialgebraic j {x | eval₂Hom j x p = 0}
  | gt (p : Poly n k) : Semialgebraic j {x | 0 < eval₂Hom j x p}
  | compl {X} : Semialgebraic j X → Semialgebraic j Xᶜ
  | inter {X Y} : Semialgebraic j X → Semialgebraic j Y → Semialgebraic j (X ∩ Y)

theorem basic_closed (j : k →+* K) {F : Set (Poly n k)} (h : F.Finite) :
    Semialgebraic j {x | ∀ p ∈ F, 0 ≤ eval₂Hom j x p} := by
  refine Set.Finite.induction_on (C := fun s => Semialgebraic j {x | ∀ p ∈ s, 0 ≤ eval₂Hom j x p}) h ?_ ?_
  ·
    convert Semialgebraic.eq (n := n) (j := j) 0 using 1
    ext; simp
  · intro a s _ _ ih
    convert Semialgebraic.inter (Semialgebraic.lt (j := j) a).compl ih using 1
    ext; simp

end Dissertation.Positiv
