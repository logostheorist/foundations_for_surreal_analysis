import SurrealAnalysis.Transfer.P2WitnessSupport

/-! The final avoidance step in Proposition N. A locally constant
function on a real ray is constant there by the supremum argument.
The only unary tameness facts used concern the local constancy locus
and the individual fibers of chosen coordinates. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open Set
open scoped Classical

def LocallyConstant (z : ℝ → ℝ) (x : ℝ) :=
  ∃ a b, a < x ∧ x < b ∧ ∀ y ∈ Ioo a b, z y = z x

def HasInterval (S : Set ℝ) := ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ S

structure UnaryTame (z : ℝ → ℝ) : Prop where
  locus : BddAbove {x | LocallyConstant z x} ∨ ∃ R, ∀ t > R, LocallyConstant z t
  fibres : ∀ T (c : ℝ), {t | T < t ∧ z t = c}.Finite ∨ HasInterval {t | T < t ∧ z t = c}

theorem constant_ray {z : ℝ → ℝ} {R : ℝ} (k : ∀ t > R, LocallyConstant z t)
    {x y : ℝ} (hx : R < x) (xy : x ≤ y) : z y = z x := by
  let S := {t | x ≤ t ∧ t ≤ y ∧ z t = z x}
  have a : x ∈ S := ⟨le_rfl,xy,rfl⟩
  have b : y ∈ upperBounds S := fun _ h => h.2.1
  have h := le_csSup (show BddAbove S from ⟨y,b⟩) a
  have u : sSup S ≤ y := csSup_le ⟨_,a⟩ b
  obtain ⟨l,r,ll,lr,v⟩ := k (sSup S) (hx.trans_le h)
  obtain ⟨t,ht,tl⟩ := exists_lt_of_lt_csSup ⟨_,a⟩ ll
  have e := (v t ⟨tl,(le_csSup ⟨y,b⟩ ht).trans_lt lr⟩).symm.trans ht.2.2
  rcases u.eq_or_lt with eq|lt
  · exact eq ▸ e
  obtain ⟨w,q,s⟩ := exists_between (lt_min lr lt)
  have i := lt_min_iff.mp s
  have g : w ∈ S := ⟨h.trans q.le,i.2.le,(v w ⟨ll.trans q,i.1⟩).trans e⟩
  exact False.elim (q.not_le (le_csSup ⟨y,b⟩ g))

theorem finite_tail {z : ℝ → ℝ} (k : UnaryTame z) (grows : ∀ t > 0, t < z t) :
    ∃ T, ∀ (n : ℕ), {t | T < t ∧ z t = n}.Finite := by
  rcases k.locus with ⟨T,p⟩|⟨R,p⟩
  · refine ⟨T,fun n => (k.fibres T n).resolve_right ?_⟩
    rintro ⟨a,b,h,i⟩
    obtain ⟨x,l,r⟩ := exists_between h
    have v := i ⟨l,r⟩
    exact v.1.not_le (p (show LocallyConstant z x from
      ⟨a,b,l,r,fun y hy => (i hy).2.trans v.2.symm⟩))
  · obtain ⟨x,hx⟩ := exists_gt (max R 0)
    obtain ⟨y,hy⟩ := exists_gt (max x (z x))
    have a := max_lt_iff.mp hx
    have b := max_lt_iff.mp hy
    have e := constant_ray p a.1 b.1.le
    exact False.elim ((grows y (a.2.trans b.1)).not_le (e.trans_le b.2.le))

theorem avoid_integers {I : Type u} (s : Finset I) (z : I → ℝ → ℝ)
    (k : ∀ i ∈ s, UnaryTame (z i)) (grows : ∀ i ∈ s, ∀ t > 0, t < z i t) :
    ∃ t > 0, ∀ i ∈ s, ∀ n : ℕ, z i t ≠ n := by
  have h (i : s) := finite_tail (k i i.property) (grows i i.property)
  choose T f using h
  obtain ⟨R,b⟩ := (s.finite_toSet.image fun i => if h : i ∈ s then T ⟨i,h⟩ else 0).bddAbove
  let bad := ⋃ i : s, ⋃ n : ℕ, {t | T i < t ∧ z i t = n}
  have small : bad.Countable :=
    countable_iUnion fun i => countable_iUnion fun n => (f i n).countable
  obtain ⟨t,l,r⟩ := B064.avoid (max R 0) (max R 0+1) (lt_add_one _) _ small
  have a := max_lt_iff.mp l.1
  refine ⟨t,a.2,?_⟩
  intro i hi n e
  have m : T ⟨i,hi⟩ ≤ R := b ⟨i,hi,dif_pos hi⟩
  exact r (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨n,m.trans_lt a.1,e⟩⟩)

end Dissertation.Phase2.Witness.Naturals
