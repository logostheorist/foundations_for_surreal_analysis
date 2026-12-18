import SurrealAnalysis.RealAlgebra.RealLocus
import Mathlib.Algebra.Polynomial.Eval
import Mathlib.Algebra.Ring.SumsOfSquares

/-! The original cone with F and G empty consists of sums of squares.
For a positive square root of two with the usual rational basis, construct
conjugation and check the failure and repair of both certificates. -/
noncomputable section
namespace Dissertation.Positiv
open MvPolynomial
variable {k K : Type*} [LinearOrderedField k] [LinearOrderedField K]

def coords (u : k) (c : ℚ × ℚ) : k := (c.1 : k) + (c.2 : k)*u

/-- The basis presentation of the ordered field ℚ(√2). -/
structure RootTwo (u : k) : Prop where
  pos : 0 < u
  square : u*u = 2
  basis : ∀ x : k, ∃! c : ℚ × ℚ, coords u c = x

namespace RootTwo
variable {u : k} (d : RootTwo u)

def flip (x : k) : k := coords (-u) (d.basis x).choose

theorem on_coords (a b : ℚ) : d.flip (coords u (a,b)) = coords (-u) (a,b) := by
  exact congrArg (coords (-u)) ((d.basis _).unique (d.basis _).choose_spec.1 rfl)

private theorem product (t : k) (ht : t*t = 2) (a b c e : ℚ) :
    coords t (a,b) * coords t (c,e) = coords t (a*c+2*b*e,a*e+b*c) := by
  simp only [coords,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  calc
    _ = (a:k)*c + (t*t)*b*e + ((a:k)*e + (b:k)*c)*t := by ring
    _ = _ := by rw [ht]

def conjugation : k →+* k where
  toFun := d.flip
  map_one' := by simpa [coords] using d.on_coords 1 0
  map_zero' := by simpa [coords] using d.on_coords 0 0
  map_add' := by
    intro x y
    change d.flip (x+y) = d.flip x + d.flip y
    obtain ⟨⟨a,b⟩,rfl,_⟩ := d.basis x
    obtain ⟨⟨c,e⟩,rfl,_⟩ := d.basis y
    have sum (t : k) : coords t (a,b) + coords t (c,e) = coords t (a+c,b+e) := by
      simp only [coords,Rat.cast_add]
      ring
    rw [sum,d.on_coords,d.on_coords,d.on_coords,sum]
  map_mul' := by
    intro x y
    change d.flip (x*y) = d.flip x * d.flip y
    obtain ⟨⟨a,b⟩,rfl,_⟩ := d.basis x
    obtain ⟨⟨c,e⟩,rfl,_⟩ := d.basis y
    rw [product u d.square,d.on_coords,d.on_coords,d.on_coords,
      product (-u) (by rw [neg_mul_neg,d.square])]

theorem conjugate_root : d.conjugation u = -u := by
  change d.flip u = -u
  simpa [coords] using d.on_coords 0 1

end RootTwo

def oldCone (k : Type*) [LinearOrderedField k] : Set (Poly 1 k) :=
  {q | IsSumSq q}

theorem squares_preserved (f : Poly 1 k →+* k) :
    ∀ q ∈ oldCone k, 0 ≤ f q := by
  intro q hq
  change IsSumSq q at hq
  induction hq with
  | zero => rw [map_zero]
  | sq_add a s _ ih =>
    rw [map_add,map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

theorem counterexample {u : k} (d : RootTwo u) {j : k →+* K} (ord : StrictMono j) :
    (∀ x : Fin 1 → K, 0 < eval₂Hom j x (C u)) ∧
    ¬ NonnegCert (oldCone k) (C u) ∧ ¬ StrictCert (oldCone k) (C u) := by
  let f := eval₂Hom d.conjugation (fun _ : Fin 1 => 0)
  have neg : f (C u) < 0 := by
    rw [show f (C u) = d.conjugation u from eval₂Hom_C _ _ _,d.conjugate_root]
    exact neg_lt_zero.mpr d.pos
  refine ⟨fun x => ?_,fun h => neg.not_le (nonneg_sound f (squares_preserved f) h),
    fun h => neg.asymm (strict_sound f (squares_preserved f) h)⟩
  rw [eval₂Hom_C]
  exact (map_zero j).symm.trans_lt (ord d.pos)

/-- With the repaired coefficients, use u*p = p² and u⁻¹*p = 1. -/
theorem repaired_constant {u : k} (pos : 0 < u) (n : ℕ) :
    NonnegCert (P (n := n) (k := k) ∅ ∅) (C u) ∧
    StrictCert (P (n := n) (k := k) ∅ ∅) (C u) := by
  have inc : ∀ q ∈ S (n := n) (k := k) ∅, q ∈ P ∅ ∅ :=
    fun q h => ⟨q,h,0,(Ideal.span _).zero_mem,add_zero _⟩
  have z := inc _ (S _).zero_mem
  refine ⟨⟨_,inc _ (scalar_in _ pos),_,z,1,one_pos,by simp [pow_two]⟩,
    ⟨_,inc _ (scalar_in _ (inv_pos.mpr pos)),_,z,?_⟩⟩
  rw [← map_mul,inv_mul_cancel₀ pos.ne',map_one,add_zero]

/-- A stronger form of the ordered-ring obstruction. Allow *every*
coefficient specializing nonnegatively at t = 0. Any positive scalar
for the lowest-coefficient order on ℤ[t] is among them. -/
def specialCone : Subsemiring (Poly 1 (Polynomial ℤ)) :=
  Subsemiring.closure {q |
    q = C Polynomial.X * X 0 ∨
    (∃ c : Polynomial ℤ, 0 ≤ c.eval 0 ∧ q = C c) ∨ ∃ f, q = f^2}

theorem specialization (i : Polynomial ℤ →+* K) (pos : 0 < i Polynomial.X) :
    (∀ x : Fin 1 → K, 0 ≤ eval₂Hom i x (C Polynomial.X * X 0) →
      0 ≤ eval₂Hom i x (X 0)) ∧
    ¬ NonnegCert (specialCone : Set (Poly 1 (Polynomial ℤ))) (X 0) := by
  constructor
  · intro x h
    rw [map_mul,eval₂Hom_C] at h
    exact nonneg_of_mul_nonneg_right h pos
  · let f : Poly 1 (Polynomial ℤ) →+* ℤ :=
      eval₂Hom (Polynomial.evalRingHom 0) (fun _ => -1)
    have ok : ∀ q ∈ specialCone, 0 ≤ f q := by
      intro q hq
      unfold specialCone at hq
      induction hq using Subsemiring.closure_induction with
      | mem q h =>
        rcases h with rfl | ⟨c,hc,rfl⟩ | ⟨u,rfl⟩
        · simp [f]
        · rw [show f (C c) = c.eval 0 from eval₂Hom_C _ _ _]
          exact hc
        · rw [map_pow]; exact sq_nonneg _
      | zero => rw [map_zero]
      | one => rw [map_one]; exact zero_le_one
      | add _ _ _ _ a b => rw [map_add]; exact add_nonneg a b
      | mul _ _ _ _ a b => rw [map_mul]; exact mul_nonneg a b
    intro cert
    have bad := nonneg_sound f ok cert
    simp [f] at bad

end Dissertation.Positiv
