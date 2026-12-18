import Mathlib.Data.Real.Basic

/-! Theorem 8. Positions in the two standard forms are aligned from the left.
No assumption of finite length or of predecessor positions is made. -/
noncomputable section
namespace Dissertation.Nested
variable {X I : Type*} [LinearOrder I]

structure Forms (X I : Type*) where
  term : X → I → Option (X × ℝ)
  pureNZ : X → Prop

def sgn (r : ℝ) : ℝ := if 0 < r then 1 else -1

theorem sgn_idem (r : ℝ) : sgn (sgn r) = sgn r := by
  unfold sgn
  split <;> simp

namespace Forms
variable (F : Forms X I)

/-- Every term of x, together with all preceding terms, occurs unchanged in y. -/
def Prefix (x y : X) : Prop :=
  ∀ i, F.term x i ≠ none → ∀ j, j ≤ i → F.term x j = F.term y j

def Before (x y : X) (i : I) : Prop :=
  ∀ j, j < i → F.term x j = F.term y j

def Ends (x : X) (i : I) : Prop :=
  ∀ j, i < j → F.term x j = none

/-- Each positive level selects one position of the right hand form.
The left form must actually end there, with the normalized coefficient. -/
def Level : ℕ → X → X → Prop
  | 0, x, y => F.Prefix x y
  | n+1, x, y => ∃ i a b r, F.pureNZ a ∧ F.pureNZ b ∧ r ≠ 0 ∧
      F.Before x y i ∧ F.term x i = some (a, sgn r) ∧ F.Ends x i ∧
      F.term y i = some (b, r) ∧ Level n a b

def Rel (x y : X) := ∃ n, F.Level n x y

variable {F} {x y z : X} {n m : ℕ}

theorem level_refl (F : Forms X I) (x : X) : F.Level 0 x x :=
  fun _ _ _ _ => rfl

theorem extend (xy : F.Level n x y) (yz : F.Prefix y z) : F.Level n x z := by
  cases n with
  | zero =>
    change F.Prefix x y at xy
    intro i hi j hj
    exact (xy i hi j hj).trans (yz i (by rwa [← xy i hi i le_rfl]) j hj)
  | succ n =>
    obtain ⟨i,a,b,r,pa,pb,hr,p,t,e,u,h⟩ := xy
    have same := yz i (by simp [u])
    exact ⟨i,a,b,r,pa,pb,hr,fun j hj => (p j hj).trans (same j hj.le),
      t,e,(same i le_rfl).symm.trans u,h⟩

/-- A prefix retaining the last position is the entire form. If it omits
that position, all its terms precede the position changed in z. -/
theorem prefix_step (xy : F.Prefix x y) (yz : F.Level (m+1) y z) :
    F.Level 0 x z ∨ F.Level (m+1) x z := by
  obtain ⟨i,b,c,r,pb,pc,hr,p,t,e,u,h⟩ := yz
  by_cases atI : F.term x i = none
  · left
    intro j hj k hk
    have ji : j < i := by
      by_contra! ij
      have bad := (xy j hj i ij).trans t
      simp [atI] at bad
    exact (xy j hj k hk).trans (p k (lt_of_le_of_lt hk ji))
  · right
    have same := xy i atI
    refine ⟨i,b,c,r,pb,pc,hr,fun j hj => (same j hj.le).trans (p j hj),
      (same i le_rfl).trans t,?_,u,h⟩
    intro j hj
    by_contra hjx
    exact hjx ((xy j hjx j le_rfl).trans (e j hj))

/-- One of the two given levels always suffices. -/
theorem compose (xy : F.Level n x y) (yz : F.Level m y z) :
    F.Level n x z ∨ F.Level m x z := by
  induction n generalizing m x y z with
  | zero =>
    cases m with
    | zero => exact Or.inl (extend xy yz)
    | succ m => exact prefix_step xy yz
  | succ n ih =>
    cases m with
    | zero => exact Or.inl (extend xy yz)
    | succ m =>
      obtain ⟨i,a,b,r,pa,pb,hr,p,t,e,u,h⟩ := xy
      obtain ⟨j,d,c,s,pd,pc,hs,q,v,g,w,k⟩ := yz
      rcases lt_trichotomy i j with ij | ij | ij
      · exact Or.inl ⟨i,a,b,r,pa,pb,hr,fun l hl =>
          (p l hl).trans (q l (hl.trans ij)),t,e,(q i ij).symm.trans u,h⟩
      · subst j
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.symm.trans v))
        rw [sgn_idem] at t
        have before : F.Before x z i := fun l hl => (p l hl).trans (q l hl)
        rcases ih h k with left | right
        · exact Or.inl ⟨i,a,c,s,pa,pc,hs,before,t,e,w,left⟩
        · exact Or.inr ⟨i,a,c,s,pa,pc,hs,before,t,e,w,right⟩
      · simp [g i ij] at u

theorem trans (xy : F.Rel x y) (yz : F.Rel y z) : F.Rel x z := by
  obtain ⟨n,h⟩ := xy
  obtain ⟨m,k⟩ := yz
  exact (compose h k).elim (fun l => ⟨n,l⟩) (fun l => ⟨m,l⟩)

theorem occupied (xy : F.Level n x y) {i : I} (hx : F.term x i ≠ none) :
    F.term y i ≠ none := by
  cases n with
  | zero =>
    change F.Prefix x y at xy
    rwa [← xy i hx i le_rfl]
  | succ n =>
    obtain ⟨j,_,_,_,_,_,_,p,_,e,u,_⟩ := xy
    rcases lt_trichotomy i j with ij | ij | ij
    · rwa [← p i ij]
    · subst i
      simp [u]
    · exact (hx (e i ij)).elim

variable (unique : ∀ v w, (∀ i, F.term v i = F.term w i) → v = w)
include unique

theorem prefix_antisymm (xy : F.Prefix x y) (yx : F.Level m y x) : x = y := by
  apply unique
  intro i
  by_cases hx : F.term x i = none
  · have hy : F.term y i = none := by
      by_contra ne
      exact occupied yx ne hx
    exact hx.trans hy.symm
  · exact xy i hx i le_rfl

theorem antisymm (xy : F.Level n x y) (yx : F.Level m y x) : x = y := by
  induction n generalizing m x y with
  | zero => exact prefix_antisymm unique xy yx
  | succ n ih =>
    cases m with
    | zero => exact (prefix_antisymm unique yx xy).symm
    | succ m =>
      obtain ⟨i,a,b,r,_,_,_,p,t,e,u,h⟩ := xy
      obtain ⟨j,d,c,s,_,_,_,_,v,g,w,k⟩ := yx
      rcases lt_trichotomy i j with ij | ij | ij
      · simp [e j ij] at w
      · subst j
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.symm.trans v))
        obtain ⟨ac,_⟩ := Prod.mk.inj (Option.some.inj (t.symm.trans w))
        subst c
        have ab := ih h k
        apply unique
        intro l
        rcases lt_trichotomy l i with li | rfl | li
        · exact p l li
        · rw [t,u,ab,sgn_idem]
        · rw [e l li,g l li]
      · simp [g i ij] at u

theorem rel_antisymm (xy : F.Rel x y) (yx : F.Rel y x) : x = y := by
  obtain ⟨_,h⟩ := xy
  obtain ⟨_,k⟩ := yx
  exact antisymm unique h k

end Forms
end Dissertation.Nested
