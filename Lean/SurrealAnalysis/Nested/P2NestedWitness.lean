import SurrealAnalysis.Nested.P2NestedRows

/-! The successor clause of nested truncation. A pivot has a shared
strictly higher part and a tail supported strictly below it. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested
open Scale (coeff active)
open scoped Classical

def Higher (z : Surreal.{u}) (e : Scale.{u}) :=
  ∀ d ∈ active z, e.val < d.val
def Lower (w : Surreal.{u}) (e : Scale.{u}) :=
  ∀ d ∈ active w, d.val < e.val

variable {x y z w : Surreal.{u}} {e d : Scale.{u}} {r : ℝ}

theorem head_higher (x : Surreal.{u}) (e : Scale.{u}) : Higher (e.weak.trunc x) e := by
  intro d a
  by_contra h
  exact (d.nonzero_iff.mpr a) (by rw [Scale.weak_coeff,if_neg h])

theorem tail_lower (x : Surreal.{u}) (e : Scale.{u}) : Lower (x - e.strict.trunc x) e := by
  intro d a
  by_contra h
  exact (d.nonzero_iff.mpr a) (by
    rw [coeff_sub,Scale.strict_coeff,if_pos (le_of_not_gt h),sub_self])

theorem segment (x : Surreal.{u}) (e : Scale.{u}) :
    e.strict.trunc x = e.weak.trunc x + e.val * real (coeff x e) := by
  rw [← term_eq,Scale.term,add_sub_cancel]

theorem standard (a : Higher z e) (b : Lower w e) (p : y = z + e.val * real r + w) :
    e.weak.trunc y = z ∧ coeff y e = r ∧ e.strict.trunc y = z + e.val * real r := by
  have g (d : Scale.{u}) : coeff y d =
      coeff z d + (if e.val = d.val then r else 0) + coeff w d := by
    rw [p,Scale.coeff_add,Pi.add_apply,Scale.coeff_add,Pi.add_apply,← pure_eq,pure_coeff]
  have m (d : Scale.{u}) (l : e.val ≤ d.val) : coeff w d = 0 :=
    not_ne_iff.mp fun h => (b d (d.nonzero_iff.mp h)).not_le l
  have n (d : Scale.{u}) (l : ¬ e.val < d.val) : coeff z d = 0 :=
    not_ne_iff.mp fun h => l (a d (d.nonzero_iff.mp h))
  have h : e.weak.trunc y = z := by
    apply Scale.coeff_injective
    funext d
    rw [Scale.weak_coeff]
    split
    next l => rw [g,m _ l.le,if_neg l.ne,add_zero,add_zero]
    next l => exact (n d l).symm
  have k : coeff y e = r := by
    rw [g,m _ le_rfl,n _ (lt_irrefl _),if_pos rfl,zero_add,add_zero]
  exact ⟨h,k,by rw [segment,h,k]⟩

def Pivot (x y : Surreal.{u}) (d e : Scale.{u}) (r : ℝ) :=
  d.weak.trunc x = e.weak.trunc y ∧ coeff x d = sgn r ∧
  d.strict.trunc x = x ∧ coeff y e = r

def StandardWitness (x y : Surreal.{u}) (d e : Scale.{u}) (r : ℝ) :=
  ∃ z w, Higher z d ∧ Higher z e ∧ Lower w e ∧
    x = z + d.val * real (sgn r) ∧ y = z + e.val * real r + w

theorem pivot_iff : Pivot x y d e r ↔ StandardWitness x y d e r := by
  constructor
  · rintro ⟨a,b,c,f⟩
    refine ⟨d.weak.trunc x,y - e.strict.trunc y,head_higher _ _,a.symm ▸ head_higher _ _,
      tail_lower _ _,?_,?_⟩
    · exact c.symm.trans (by rw [segment,b])
    · rw [a,← f,← segment,add_sub_cancel]
  · rintro ⟨z,w,l,m,n,a,b⟩
    have h : Lower 0 d := fun t ht => False.elim ((t.nonzero_iff.mpr ht) (coeff_zero t))
    obtain ⟨j,k,f⟩ := standard l h (a.trans (add_zero _).symm)
    obtain ⟨u,v,_⟩ := standard m n b
    exact ⟨j.trans u.symm,k,f.trans a.symm,v⟩

def Located (x : Surreal.{u}) (i : Ordinal.{u}) (e : Scale.{u}) :=
  ∃ h : i < (form x).size, (form x).scale ⟨i,h⟩ = e

theorem locate (h : coeff x e ≠ 0) : ∃ i, Located x i e := by
  obtain ⟨i,_,k⟩ := (initial x).only e h
  exact ⟨i.val,i.property,k⟩

variable {i j : Ordinal.{u}} {L : Scale.{u} → Surreal.{u}}

theorem Located.head (g : Located x i e) : (form x).Initial i (e.weak.trunc x) := by
  obtain ⟨h,rfl⟩ := g
  have t := (form x).initial_sum i
  rw [Series.Initial.trunc (i := ⟨i,h⟩) t (initial x) h.le]
  exact t

theorem Located.size (g : Located x i e) : nu (e.weak.trunc x) = i :=
  initial_size g.choose.le g.head

theorem Located.entry (g : Located x i e) (L : Scale.{u} → Surreal.{u}) :
    (rows L).term x i = some (L e,coeff x e) := by
  obtain ⟨h,rfl⟩ := g
  change row L (form x) _ = _
  rw [row,dif_pos h,(initial x).at_index ⟨i,h⟩ h]

theorem Located.ends (g : Located x i e) : (rows L).Ends x i ↔ e.strict.trunc x = x := by
  obtain ⟨h,rfl⟩ := g
  let b : (form x).Ix := ⟨i,h⟩
  constructor
  · intro a
    apply Scale.coeff_injective
    funext d
    rw [Scale.strict_coeff]
    split
    · rfl
    next l =>
      symm
      by_contra ne
      obtain ⟨k,_,rfl⟩ := (initial x).only d ne
      have j : b < k := ((form x).reverse b k).mp (lt_of_not_ge l)
      exact (filled.mpr k.property : row L (form x) _ ≠ none) (a _ j)
  · intro a j hj
    by_contra ne
    have k : j < (form x).size := filled.mp ne
    let c : (form x).Ix := ⟨j,k⟩
    have u := Scale.strict_coeff x ((form x).scale b) ((form x).scale c)
    have m := ((form x).reverse b c).mpr hj
    rw [a,if_neg m.not_le,(initial x).at_index c k] at u
    exact (form x).nonzero c u

theorem Located.before (inj : Function.Injective L) (a : Located x i d) (b : Located y i e) :
    (rows L).Before x y i ↔ d.weak.trunc x = e.weak.trunc y := by
  have p := form_take a.choose.le a.head
  have q := form_take b.choose.le b.head
  constructor
  · intro h
    have t := row_eq inj a.choose.le b.choose.le h
    rw [← p,← q] at t
    exact NormalForm.unique_value (represents_form _) (t.symm ▸ represents_form _)
  · intro h j l
    have t := p.symm.trans ((congrArg form h).trans q)
    change row L (form x) _ = row L (form y) _
    rw [← take_row a.choose.le j l,← take_row b.choose.le j l,t]


theorem unrow {a : Surreal.{u}} (h : (rows L).term x i = some (a,r)) :
    ∃ e, Located x i e ∧ L e = a ∧ coeff x e = r := by
  have t : i < (form x).size := filled.mp (show row L (form x) i ≠ none from
    fun g => (Option.some_ne_none _ (h.symm.trans g)))
  have p : Located x i ((form x).scale ⟨i,t⟩) := ⟨t,rfl⟩
  exact ⟨_,p,Prod.mk.inj (Option.some.inj ((p.entry _).symm.trans h))⟩

theorem level_step (inj : Function.Injective L) (n : ℕ) :
    (rows L).Level (n+1) x y ↔
    ∃ d e r, (PurelyInfinite (L d) ∧ L d ≠ 0) ∧ (PurelyInfinite (L e) ∧ L e ≠ 0) ∧
      r ≠ 0 ∧ StandardWitness x y d e r ∧ (rows L).Level n (L d) (L e) := by
  constructor
  · rintro ⟨i,a,b,r,pa,pb,h,u,s,f,t,k⟩
    obtain ⟨d,ld,rfl,hd⟩ := unrow s
    obtain ⟨e,le,rfl,he⟩ := unrow t
    exact ⟨d,e,r,pa,pb,h,pivot_iff.mp
      ⟨(ld.before inj le).mp u,hd,ld.ends.mp f,he⟩,k⟩
  · rintro ⟨d,e,r,pa,pb,h,a,k⟩
    obtain ⟨eq,p,b,q⟩ := pivot_iff.mpr a
    obtain ⟨i,ld⟩ := locate (show coeff x d ≠ 0 by rw [p,sgn];split <;> simp)
    obtain ⟨j,le⟩ := locate (show coeff y e ≠ 0 by rwa [q])
    have same := ld.size.symm.trans ((congrArg nu eq).trans le.size)
    subst j
    exact ⟨i,L d,L e,r,pa,pb,h,(ld.before inj le).mpr eq,
      (ld.entry L).trans (by rw [p]),ld.ends.mpr b,(le.entry L).trans (by rw [q]),k⟩

/-- Explicit numerical level relation with no predicates on row positions. -/
def level (L : Scale.{u} → Surreal.{u}) : ℕ → Surreal.{u} → Surreal.{u} → Prop
  | 0, a, b => Truncation a b
  | n+1, a, b => ∃ d e r, (PurelyInfinite (L d) ∧ L d ≠ 0) ∧
      (PurelyInfinite (L e) ∧ L e ≠ 0) ∧ r ≠ 0 ∧ StandardWitness a b d e r ∧
      level L n (L d) (L e)

theorem level_iff (inj : Function.Injective L) (n : ℕ) :
    level L n x y ↔ (rows L).Level n x y := by
  induction n generalizing x y with
  | zero => exact (row_prefix inj).symm
  | succ n ih => simp only [level,level_step inj,ih]

def related (L : Scale.{u} → Surreal.{u}) (x y : Surreal.{u}) := ∃ n, level L n x y

theorem compose_levels (inj : Function.Injective L) {n m : ℕ}
    (h : level L n x y) (g : level L m y z) : level L n x z ∨ level L m x z := by
  simp only [level_iff inj] at *
  exact Forms.compose h g

theorem partial_order (inj : Function.Injective L) :
    IsPartialOrder {x : Surreal.{u} // x ≠ 0} (fun a b => related L a.val b.val) := by
  have e : related L = (rows L).Rel := by
    funext a b
    exact propext (exists_congr fun n => level_iff inj n)
  rw [e]
  exact nonzero_order inj

end Dissertation.Phase2.Truncations
