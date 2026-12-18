import SurrealAnalysis.Paths.P2Paths

/-! Theorem 61 reduction. Ignore paths of value zero. An infinite
multiplicity and an ascending sequence of scales are separate obstructions. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta Classical
variable {x y : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}

def Single (x : Surreal.{u}) := ∃ (e : Scale.{u}) (r : ℝ), x = e.val * real r

theorem single_term (h : y ∈ terms x) : Single y := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨_,_,term_eq _ _⟩

theorem Single.mul (a : Single x) (b : Single y) : Single (x*y) := by
  obtain ⟨e,r,rfl⟩ := a
  obtain ⟨f,s,rfl⟩ := b
  exact ⟨scaleProduct e f,r*s,by rw [← pure_eq,← pure_eq,← pure_eq,pure_mul]⟩

theorem single_value (h : Pre d) (p : Branch x) : Single (value d p) := by
  rw [value]
  split
  next hit =>
    obtain ⟨r,_,b,k⟩ := h.1 _ hit.choose_spec
    obtain ⟨e,he⟩ := Dissertation.B047.onto b
    apply Single.mul
    · induction hit.choose with
      | zero => exact ⟨unitScale,1,by simp [unit_val]⟩
      | succ n ih =>
        rw [Finset.prod_range_succ]
        apply ih.mul
        cases n with
        | zero => exact single_term p.property.1
        | succ n => exact single_term (p.property.2 n)
    exact ⟨e,r,by rw [k,← he,scale_value,mul_comm]⟩
  exact ⟨unitScale,0,by simp⟩

theorem Single.live (a : Single x) {e : Scale.{u}} (m : Scale.coeff x e ≠ 0) :
    x ≠ 0 ∧ Arch x e.val ∧ ∀ f, Scale.coeff x f ≠ 0 → e = f := by
  obtain ⟨s,r,rfl⟩ := a
  have v : r ≠ 0 := by rintro rfl; simp [coeff_zero] at m
  have k := Truncations.multiple_support s v
  have b := e.nonzero_iff.mp m
  have t : e = s := by rw [k] at b; exact b
  subst s
  refine ⟨mul_ne_zero e.pos.ne' (fun l => v (real.injective (l.trans (map_zero _).symm))),?_,?_⟩
  · rw [← pure_eq]; exact ⟨pure_dom _ _,by rw [pure_eq]; exact scaled_dom _ v⟩
  intro f l
  have q := f.nonzero_iff.mp l
  rw [k] at q
  exact (show f = e from q).symm

variable {I : Type v} {f : I → Surreal.{u}}

def NoChain (f : I → Surreal.{u}) := ∀ a : ℕ → I, Function.Injective a →
  (∀ n, f (a n) ≠ 0) → (∀ n, Dom (f (a n)) (f (a (n+1)))) → False

theorem summable (s : ∀ i, Single (f i)) (h : NoChain f) : Summation.Summable f := by
  constructor
  · letI : IsStrictOrder Scale.{u} Dissertation.B047.earlier :=
      { irrefl := fun _ => lt_irrefl _, trans := fun _ _ _ l r => lt_trans r l }
    apply Set.wellFoundedOn_iff_no_descending_seq.mpr
    intro b p
    choose a ha using fun n => Summation.mem_union.mp (p n)
    have t := fun n => (s (a n)).live (ha n)
    apply h a
    · intro i j k
      apply b.injective
      apply (t i).2.2
      rw [k]
      exact ha j
    · exact fun n => (t n).1
    intro n
    have l : (b n).val < (b (n+1)).val := b.map_rel_iff.mpr (Nat.lt_succ_self n)
    exact (t n).2.1.1.trans ((posDom (b n).pos.le l.le).trans (t (n+1)).2.1.2)
  intro e
  by_contra bad
  let a := Set.Infinite.natEmbedding _ bad
  have t := fun n => (s (a n).val).live (e := e) (a n).property
  exact h (fun n => (a n).val) (fun _ _ k => a.injective (Subtype.ext k))
    (fun n => (t n).1) (fun n => (t n).2.1.1.trans (t (n+1)).2.1.2)

theorem path_sum (h : Pre d) (b : NoChain (value d (x := x))) :
    ∃! y, Summation.IsSum (value d (x := x)) y :=
  Summation.sum_unique (summable (single_value h) b)

end Dissertation.Phase2.Paths
