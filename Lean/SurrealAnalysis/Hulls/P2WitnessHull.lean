import SurrealAnalysis.Hulls.P2WitnessFactors
import SurrealAnalysis.Transfer.P2WitnessDelay

/-! Proposition O. Nonempty intersections, with no algebraic
closure or root-distribution hypothesis on the intersection. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Hull
open Polynomial Dissertation.SurdReview Dissertation.B060
open scoped Dissertation.Phase2.Cuesta
section Field
variable {K : Type u} [LinearOrderedField K] {F : Set (Subfield K)}

theorem common_factors {A : Subfield K} {p : K[X]}
    (one : SplitsOver A p) (nz : p ≠ 0) (all : ∀ B ∈ F, SplitsOver B p) :
    SplitsOver (sInf F) p := by
  induction one with
  | scalar x _ =>
    refine .scalar _ (Subfield.mem_sInf.mpr ?_)
    intro B h
    have a := all B h
    generalize e : C x = p at a
    cases a with
    | scalar y c => rwa [C_injective e]
    | @add p f _ hf _ =>
      exact False.elim (hf.prime.not_unit (isUnit_of_dvd_unit (show f ∣ C x by
        rw [e]; exact dvd_mul_left _ _) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
          (C_ne_zero.mp nz)))))
  | @add p f _ hf _ ih =>
    have h (B) (b : B ∈ F) := (all B b).strip nz hf
    exact .add (ih (left_ne_zero_of_mul nz) (fun B b => (h B b).2)) hf
      (fun i l => Subfield.mem_sInf.mpr fun B b => (h B b).1 i l)

theorem intersection (ne : F.Nonempty) (rc : ∀ A ∈ F, RealClosed A) :
    RealClosed (sInf F) := by
  intro p h
  by_cases nz : p = 0
  · rw [nz,← (map_zero C)]
    exact .scalar _ (Subfield.zero_mem _)
  have a (B) (b : B ∈ F) := rc B b p (fun i l => (sInf_le b : sInf F ≤ B) (h i l))
  obtain ⟨A,hA⟩ := ne
  exact common_factors (a A hA) nz a
end Field

structure Operations where
  index : Type u
  arity : index → ℕ
  eval : ∀ i, Inputs.{u} (arity i) → Surreal.{u}

variable {A B : Subfield Surreal.{u}} {X : Set Surreal.{u}} {G : Operations.{u}}

def Initial (A : Subfield Surreal.{u}) := ∀ ⦃x y⦄, Prior x y → y ∈ A → x ∈ A
def Preserved (G : Operations.{u}) (A : Subfield Surreal.{u}) :=
  ∀ i x, (∀ j, x j ∈ A) → G.eval i x ∈ A
def Admissible (G : Operations.{u}) (A : Subfield Surreal.{u}) :=
  RealClosed A ∧ Initial A ∧ Preserved G A

def eligible (G : Operations.{u}) (A : Subfield Surreal.{u}) (X : Set Surreal.{u}) :=
  {C : Subfield Surreal | C ≤ A ∧ X ⊆ (C : Set Surreal) ∧ Admissible G C}

def hull (G : Operations.{u}) (A : Subfield Surreal.{u}) (X : Set Surreal.{u}) :=
  sInf (eligible G A X)

theorem least (a : Admissible G A) (x : X ⊆ (A : Set Surreal)) :
    IsLeast (eligible G A X) (hull G A X) := by
  have mem : A ∈ eligible G A X := ⟨le_rfl,x,a⟩
  refine ⟨⟨sInf_le mem,fun _ h => Subfield.mem_sInf.mpr fun _ e => e.2.1 h,
    intersection ⟨_,mem⟩ (fun _ e => e.2.2.1),?_,?_⟩,fun _ h => sInf_le h⟩
  · intro y z p h
    exact Subfield.mem_sInf.mpr fun B e => e.2.2.2.1 p (Subfield.mem_sInf.mp h B e)
  · intro i y h
    exact Subfield.mem_sInf.mpr fun B e => e.2.2.2.2 i y
      (fun j => Subfield.mem_sInf.mp (h j) B e)

theorem independent (a : Admissible G A) (b : Admissible G B) (x : X ⊆ (A : Set Surreal))
    (ab : A ≤ B) : hull G A X = hull G B X := by
  have l := least a x
  have m := least b (x.trans (show (A : Set Surreal) ⊆ B from ab))
  exact le_antisymm (l.2 ⟨m.2 ⟨ab,x,a⟩,m.1.2⟩) (m.2 ⟨l.1.1.trans ab,l.1.2⟩)

theorem tree_initial {T : Ordinal.{u}}
    (e : ∀ z, z ∈ A ↔ length z < T) : Initial A :=
  fun _ _ p h => (e _).mpr ((prior_shorter p).trans ((e _).mp h))

theorem tree_hull {T : Ordinal.{u}} (e : ∀ z, z ∈ A ↔ length z < T)
    (a : RealClosed A) (p : ∀ i, TreeMap (G.eval i) T) (x : X ⊆ (A : Set Surreal)) :
    IsLeast (eligible G A X) (hull G A X) :=
  least ⟨a,tree_initial e,fun i y h => (e _).mpr (p i y fun j => (e _).mp (h j))⟩ x

theorem ambient_root {p : Polynomial Surreal.{u}} (a : RealClosed A) (nz : p ≠ 0)
    (c : Over (A : Set Surreal) p) {y : Surreal.{u}} (h : p.eval y = 0) : y ∈ A :=
  (a p c).root nz h

end Dissertation.Phase2.Witness.Hull
