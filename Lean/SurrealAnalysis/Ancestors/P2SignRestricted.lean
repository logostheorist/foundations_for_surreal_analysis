import SurrealAnalysis.Ancestors.P2SignAncestors
import SurrealAnalysis.Compounds.P2CompoundExactGrid

/-! A restricted supply of unary words does not suffice for typed term
closure. The two negative integers -1 and -3 suffice to distinguish them. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Generation.Restricted
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.Phase2.Compounds.Syntax (U generated_step)

abbrev Unary := Surreal.{u} → Surreal.{u}

inductive Word : Unary.{u} → Prop
  | identity : Word id
  | threshold : Word Dissertation.Selectors.step
  | comp {f g} : Word f → Word g → Word (f ∘ g)

inductive Ring : Unary.{u} → Prop
  | word {f} : Word f → Ring f
  | const (z : ℤ) : Ring (fun _ => z)
  | add {f g} : Ring f → Ring g → Ring (f+g)
  | sub {f g} : Ring f → Ring g → Ring (f-g)
  | mul {f g} : Ring f → Ring g → Ring (f*g)

inductive Poly : Unary.{u} → Prop
  | var : Poly id
  | const (z : ℤ) : Poly (fun _ => z)
  | add {f g} : Poly f → Poly g → Poly (f+g)
  | sub {f g} : Poly f → Poly g → Poly (f-g)
  | mul {f g} : Poly f → Poly g → Poly (f*g)

variable {f : Unary.{u}}

theorem word_form (p : Word f) : f = id ∨ ∃ c : ℤ, ∀ x < 0, f x = c := by
  induction p with
  | identity => exact .inl rfl
  | threshold => exact .inr ⟨0,fun _ h => by simp [Dissertation.Selectors.step,h]⟩
  | @comp f g pf pg a b =>
    rcases a with rfl|a
    · exact b
    rcases b with rfl|⟨c,h⟩
    · exact .inr a
    have z : ∀ y : Surreal.{u}, (∃ n : ℤ, y = n) → ∃ n : ℤ, f y = n := by
      clear a
      induction pf with
      | identity => exact fun _ h => h
      | threshold =>
        intro y _
        rcases lt_or_ge y 0 with l|l
        · exact ⟨0,by simp [Dissertation.Selectors.step,l]⟩
        exact ⟨1,by simp [Dissertation.Selectors.step,not_lt.mpr l]⟩
      | comp _ _ l r => exact fun y v => l _ (r y v)
    obtain ⟨n,q⟩ := z c ⟨_,rfl⟩
    exact .inr ⟨n,fun x hx => by rw [Function.comp_apply,h _ hx,q]⟩

theorem polynomial_on_negative (p : Ring f) :
    ∃ g : Unary.{u}, Poly g ∧ ∀ x < 0, f x = g x := by
  induction p with
  | word h =>
    rcases word_form h with rfl|⟨n,t⟩
    · exact ⟨id,.var,fun _ _ => rfl⟩
    exact ⟨_,.const n,t⟩
  | const n => exact ⟨_,.const n,fun _ _ => rfl⟩
  | add _ _ l r | sub _ _ l r | mul _ _ l r =>
    obtain ⟨g,h,t⟩ := l
    obtain ⟨k,q,b⟩ := r
    first
    | exact ⟨_,.add h q,fun x hx => congrArg₂ (· + ·) (t x hx) (b x hx)⟩
    | exact ⟨_,.sub h q,fun x hx => congrArg₂ (· - ·) (t x hx) (b x hx)⟩
    | exact ⟨_,.mul h q,fun x hx => congrArg₂ (· * ·) (t x hx) (b x hx)⟩

theorem parity (p : Poly f) :
    ∃ a b : ℤ, f (-1) = a ∧ f (-3) = b ∧ ∃ d : ℤ, a-b = 2*d := by
  induction p with
  | var => exact ⟨-1,-3,by simp,by simp,1,by norm_num⟩
  | const n => exact ⟨n,n,rfl,rfl,0,by ring⟩
  | add _ _ l r =>
    obtain ⟨a,b,h,t,d,u⟩ := l
    obtain ⟨c,e,i,j,k,v⟩ := r
    exact ⟨a+c,b+e,by simp only [Pi.add_apply,h,i,Int.cast_add],
        by simp only [Pi.add_apply,t,j,Int.cast_add],d+k,by linarith⟩
  | sub _ _ l r =>
    obtain ⟨a,b,h,t,d,u⟩ := l
    obtain ⟨c,e,i,j,k,v⟩ := r
    exact ⟨a-c,b-e,by simp only [Pi.sub_apply,h,i,Int.cast_sub],
        by simp only [Pi.sub_apply,t,j,Int.cast_sub],d-k,by linarith⟩
  | mul _ _ l r =>
    obtain ⟨a,b,h,t,d,u⟩ := l
    obtain ⟨c,e,i,j,k,v⟩ := r
    exact ⟨a*c,b*e,by simp only [Pi.mul_apply,h,i,Int.cast_mul],
        by simp only [Pi.mul_apply,t,j,Int.cast_mul],d*c+b*k,by rw [show a*c-b*e = (a-b)*c+b*(c-e) by ring,u,v]; ring⟩

def shifted (x : Surreal.{u}) := Dissertation.Selectors.step (x+1)

theorem not_in_ring : ¬ Ring shifted.{u} := by
  intro p
  obtain ⟨g,q,b⟩ := polynomial_on_negative p
  obtain ⟨i,j,r,t,d,v⟩ := parity q
  have e : (1 : Surreal.{u}) = i := by
    simpa [shifted,Dissertation.Selectors.step] using (b (-1) (by norm_num)).trans r
  have l : (0 : Surreal.{u}) = j := by
    have a : (-3 : Surreal.{u})+1 < 0 := by norm_num
    simpa only [shifted,Dissertation.Selectors.step,if_pos a] using (b (-3) (by norm_num)).trans t
  have i1 : (1 : ℤ) = i := by exact_mod_cast e
  have j0 : (0 : ℤ) = j := by exact_mod_cast l
  omega

theorem typed_shift :
    Compounds.Syntax.Generated (liftOne shifted.{u}) :=
  .comp (a := fun _ => fun x => x 0 + 1) generated_step
    (fun _ => Compounds.Syntax.Generated.add (.coord _) (.literal _))

end Dissertation.Phase2.Signs.Generation.Restricted
