import SurrealAnalysis.Nested.Nested

/-! The first two positions of the three forms 1, 1+exp(b), 1+2exp(b)
where b is a negative nonzero purely infinite exponent. Only b R₀ b is
used. Its own term row is irrelevant, so the example leaves it arbitrary. -/
noncomputable section
namespace Dissertation.Nested.Example

inductive Code | zero | b | x | y | z
open Code

def forms (row : ℕ → Option (Code × ℝ)) : Forms Code ℕ where
  pureNZ v := v = b
  term
    | zero, _ => none
    | b, i => row i
    | x, 0 | y, 0 | z, 0 => some (zero, 1)
    | y, 1 => some (b, 1)
    | z, 1 => some (b, 2)
    | _, _ => none

theorem fixed_level_fails (row : ℕ → Option (Code × ℝ)) :
    let F := forms row
    F.Level 0 x y ∧ F.Level 1 y z ∧ F.Level 0 x z ∧ ¬ F.Level 1 x z ∧
    F.Level 0 y y ∧ ¬ F.Level 0 y z := by
  let F := forms row
  have cut (v : Code) (head : F.term v 0 = some (zero, 1)) : F.Level 0 x v := by
    intro i hi j hj
    cases i with
    | zero =>
      have := Nat.eq_zero_of_le_zero hj
      subst j
      exact head.symm
    | succ i => exact (hi rfl).elim
  refine ⟨cut y rfl, ?_, cut z rfl, ?_, F.level_refl y, ?_⟩
  · refine ⟨1,b,b,2,rfl,rfl,by norm_num,?_,?_,?_,rfl,F.level_refl b⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      rfl
    · simp [F, forms, sgn, show (0:ℝ) < 2 by norm_num]
    · intro i hi
      match i with
      | 0 | 1 => omega
      | _+2 => rfl
  · intro bad
    obtain ⟨i,a,_,_,pa,_,_,_,t,_⟩ := bad
    change a = b at pa
    subst a
    cases i <;> simp [forms] at t
  · intro bad
    change F.Prefix y z at bad
    have eq := bad 1 (by simp [F, forms]) 1 le_rfl
    norm_num [F, forms] at eq

end Dissertation.Nested.Example
