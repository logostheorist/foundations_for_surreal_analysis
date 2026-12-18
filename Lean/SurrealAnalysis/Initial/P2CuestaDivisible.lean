import SurrealAnalysis.Initial.P2CuestaInitial

/-! Ehrlich's divisible initial subgroup lemma, with an explicit hull. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

universe v
variable {A : Type v} [AddCommGroup A]

def Divisible (S : Set A) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x ∈ S, ∃ y ∈ S, n • y = x

def DivisibleGroup (A : Type v) [AddCommGroup A] : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x : A, ∃ y, n • y = x

def hull (H : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ H}
  zero_mem' := ⟨1,one_ne_zero,by rw [zsmul_zero];exact H.zero_mem⟩
  add_mem' := by
    rintro a b ⟨n,hn,h⟩ ⟨m,hm,k⟩
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    rw [zsmul_add,mul_zsmul,mul_comm m n,mul_zsmul]
    exact H.add_mem (H.zsmul_mem h m) (H.zsmul_mem k n)
  neg_mem' := by
    rintro a ⟨n,h,k⟩
    exact ⟨n,h,by rw [zsmul_neg];exact H.neg_mem k⟩

theorem into_hull (H : AddSubgroup A) : H ≤ hull H :=
  fun a h => ⟨1,one_ne_zero,by rwa [one_zsmul]⟩

theorem hull_divisible (d : DivisibleGroup A) (H : AddSubgroup A) :
    Divisible (hull H : Set A) := by
  rintro n hn x ⟨m,hm,h⟩
  obtain ⟨y,rfl⟩ := d n hn x
  exact ⟨y,⟨m*n,mul_ne_zero hm hn,by rwa [mul_zsmul]⟩,rfl⟩

theorem divisible : DivisibleGroup Surreal.{u} := by
  intro n h x
  exact ⟨x/n,by rw [zsmul_eq_mul,mul_div_cancel₀ _ (Int.cast_ne_zero.2 h)]⟩

variable {G : AddSubgroup Surreal.{u}} {n : ℤ}

theorem divisible_mem (d : Divisible (G : Set Surreal)) (h : n ≠ 0) (m : n • x ∈ G) :
    x ∈ G := by
  obtain ⟨y,k,e⟩ := d n h _ m
  rw [zsmul_eq_mul,zsmul_eq_mul] at e
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 h) e ▸ k

theorem rational_mem (d : Divisible (G : Set Surreal)) (q : ℚ) (m : x ∈ G) :
    (q : Surreal) * x ∈ G := by
  apply divisible_mem d (n := q.den) (Nat.cast_ne_zero.2 q.den_ne_zero)
  rw [zsmul_eq_mul,Int.cast_natCast,Rat.cast_def,← mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 q.den_ne_zero),← zsmul_eq_mul]
  exact G.zsmul_mem m _

theorem good_rat (d : Divisible (G : Set Surreal)) (q : ℚ) (h : Good G x) :
    Good G ((q : Surreal) * x) :=
  good_product (S := Set.range (fun q : ℚ => (q : Surreal))) (T := G)
    (fun _ ⟨k,e⟩ _ m => e ▸ rational_mem d k m)
    (initial_rationals _ ⟨q,rfl⟩) h

theorem good_div (d : Divisible (G : Set Surreal)) (hn : n ≠ 0) (h : Good G (n • x)) :
    Good G x := by
  have k := good_rat d ((n:ℚ)⁻¹) h
  rwa [Rat.cast_inv,Rat.cast_intCast,zsmul_eq_mul,inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hn)] at k

def generated (S : Set Surreal.{u}) := hull (AddSubgroup.closure S)

theorem generated_le {S : Set Surreal.{u}} (h : S ⊆ G)
    (d : Divisible (G : Set Surreal)) : generated S ≤ G := by
  rintro x ⟨n,hn,m⟩
  exact divisible_mem d hn ((G.closure_le.2 h) m)

theorem generated_contains {S : Set Surreal.{u}} : S ⊆ generated S :=
  fun _ h => into_hull _ (AddSubgroup.subset_closure h)

theorem generated_divisible (S : Set Surreal.{u}) :
    Divisible (generated S : Set Surreal) := hull_divisible divisible _

theorem closure_initial {S : Set Surreal.{u}} (s : Initial S) : Initial (generated S) := by
  rintro x ⟨n,h,m⟩
  apply good_div (generated_divisible S) h
  exact AddSubgroup.closure_induction (p := fun y _ => Good (generated S) y)
    (fun y hy => (s _ hy).mono generated_contains) (good_zero _)
    (fun _ _ _ _ a b => good_sum a b) (fun _ _ a => good_neg a) m

theorem initial_insert {S : Set Surreal.{u}} (s : Initial S) {C : Sides.{u}}
    (p : Presents C x) (l : C.L ⊆ S) (r : C.R ⊆ S) : Initial (insert x S) := by
  rintro _ (rfl|k)
  · exact good_cut p (Set.mem_insert _ _)
      (fun _ m => (s _ (l m)).mono (Set.subset_insert _ _))
      (fun _ m => (s _ (r m)).mono (Set.subset_insert _ _))
  · exact (s _ k).mono (Set.subset_insert _ _)

/-- Ehr2001c, valid for arbitrary initial generators. The generated group
is divisible and is contained in every divisible subgroup containing them. -/
theorem ehrlich_c {S : Set Surreal.{u}} (s : Initial S) {C : Sides.{u}}
    (p : Presents C x) (l : C.L ⊆ S) (r : C.R ⊆ S) : Initial (generated (insert x S)) :=
  closure_initial (initial_insert s p l r)

end Dissertation.Phase2.Cuesta.Ehrlich
