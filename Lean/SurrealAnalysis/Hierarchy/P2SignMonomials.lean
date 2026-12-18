import SurrealAnalysis.Hierarchy.P2SignVeblenStage
import SurrealAnalysis.Trees.P2SignFull

/-! Construction of the surreal hierarchy. Open-ended cuts and
monomial separation, including the initial omega map. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

variable {I : Type u} {G : I → Unary.{u}} {f : Unary.{u}}
variable {x y : Surreal.{u}} {A : Sides.{u}}

def Power (x : Surreal.{u}) := ∃ t, omegaMap t = x

theorem Power.pos (h : Power x) : 0 < x := by
  obtain ⟨_,rfl⟩ := h
  exact Cuesta.omega_pos _

theorem Power.multiple (p : Power x) (q : Power y) (h : x < y) (n : ℕ) :
    x*n < y := by
  obtain ⟨_,rfl⟩ := p
  obtain ⟨_,rfl⟩ := q
  exact Cuesta.omega_multiple_lt (om_strict.lt_iff_lt.mp h) n

theorem Power.half (p : Power x) (q : Power y) (h : x < y) : x < y/2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : Surreal.{u}) < 2)]
  simpa only [Nat.cast_ofNat] using p.multiple q h 2

theorem Power.twice (p : Power x) (q : Power y) (h : x < y) : 2*x < y := by
  simpa only [Nat.cast_ofNat,mul_comm] using p.multiple q h 2

theorem Power.gap (p : Power x) (q : Power y) (h : x < y) : 2*x < y/2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : Surreal.{u}) < 2)]
  have e : 2*x*2 = x*4 := by ring
  rw [e]
  simpa only [Nat.cast_ofNat] using p.multiple q h 4

theorem double_lt (h : 0 < x) : x < 2*x := by rw [two_mul]; exact lt_add_of_pos_right _ h
theorem half_lt (h : 0 < x) : x/2 < x := by
  rw [div_lt_iff₀ (by norm_num : (0 : Surreal.{u}) < 2),mul_comm]
  exact double_lt h

def OpenEnds (A : Sides.{u}) :=
  (∀ l ∈ A.L, ∃ k ∈ A.L, l < k) ∧ ∀ r ∈ A.R, ∃ k ∈ A.R, k < r

def liftCut (C : Set Surreal.{u}) (f : Unary.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨C ∪ f '' A.L, f '' A.R⟩

def Regular (f : Unary.{u}) (C : Set Surreal.{u}) :=
  ∀ ⦃A x⦄, Presents A x → OpenEnds A → Presents (liftCut C f A) (f x)

theorem omega_regular : Regular (omegaMap.{u}) {0} := by
  intro A x p o
  apply cofinal_value (Cuesta.omega_uniform p)
  · constructor
    · rintro _ (rfl|⟨a,h,n,rfl⟩)
      · exact ⟨0,.inl rfl,le_rfl⟩
      obtain ⟨k,t,l⟩ := o.1 a h
      exact ⟨_,.inr ⟨k,t,rfl⟩,(Cuesta.omega_multiple_lt l n).le⟩
    · rintro _ ⟨a,h,n,rfl⟩
      obtain ⟨k,t,l⟩ := o.2 a h
      exact ⟨_,⟨k,t,rfl⟩,(Cuesta.omega_div_lt l n).le⟩
  constructor
  · rintro _ (rfl|⟨a,h,rfl⟩)
    · exact Cuesta.omega_pos _
    exact om_strict (p.1.1 _ h)
  rintro _ ⟨a,h,rfl⟩
  exact om_strict (p.1.2 _ h)

/-- Earlier levels, compared by absorption of one map by the other.
Only the lower map acting on the higher value is absorbed. -/
structure System (G : I → Unary.{u}) : Prop where
  omega : ∃ i, G i = omegaMap
  mono : ∀ i, StrictMono (G i)
  power : ∀ i t, Power (G i t)
  pair : ∀ i j, i = j ∨ (∀ x, G i (G j x) = G j x) ∨ (∀ x, G j (G i x) = G i x)
  regular : ∀ i, ∃ C, C ⊆ spread G {0} ∧ Regular (G i) C

def Common (G : I → Unary.{u}) (x : Surreal.{u}) := ∀ i, G i x = x

theorem System.om (s : System G) (h : Common G x) : omegaMap x = x := by
  obtain ⟨i,e⟩ := s.omega
  rw [← e,h i]

theorem System.pow (s : System G) (h : Common G x) : Power x := ⟨x,s.om h⟩

theorem System.double (s : System G) (h : Common G x) (i : I) :
    2*x < G i (2*x) :=
  (s.pow h).twice (s.power _ _) ((h i).symm.trans_lt (s.mono i (double_lt (s.pow h).pos)))

theorem System.half (s : System G) (h : Common G x) (i : I) :
    G i (x/2) < x/2 :=
  (s.power _ _).half (s.pow h) ((s.mono i (half_lt (s.pow h).pos)).trans_eq (h i))

theorem System.regular_next (s : System G) (mono : StrictMono f) (fixed : ∀ x, Common G (f x))
    (u : ∀ ⦃A x⦄, Presents A x → Presents (cut G f A) (f x)) :
    Regular f (spread G {0}) := by
  intro A x p o
  apply cofinal_value (u p)
  · constructor
    · rintro _ ⟨w,z,l,rfl⟩
      rcases l with rfl|⟨t,q,rfl⟩
      · exact ⟨_,.inl ⟨w,0,rfl,rfl⟩,le_rfl⟩
      obtain ⟨k,h,d⟩ := o.1 _ q
      have bound := (s.pow (fixed t)).twice (s.pow (fixed k)) (mono d)
      exact ⟨_,.inr ⟨k,h,rfl⟩,((word_strict s.mono w bound).trans_eq
        (word_fixed (fixed k) w)).le⟩
    · rintro _ ⟨w,z,⟨t,q,rfl⟩,rfl⟩
      obtain ⟨k,h,d⟩ := o.2 _ q
      have bound := (s.pow (fixed k)).half (s.pow (fixed t)) (mono d)
      exact ⟨_,⟨k,h,rfl⟩,((word_fixed (fixed k) w).symm.trans_lt
        (word_strict s.mono w bound)).le⟩
  constructor
  · rintro _ (⟨w,_,rfl,rfl⟩|⟨t,q,rfl⟩)
    · exact (word_strict s.mono w (s.pow (fixed x)).pos).trans_eq (word_fixed (fixed x) w)
    exact mono (p.1.1 _ q)
  rintro _ ⟨t,q,rfl⟩
  exact mono (p.1.2 _ q)

end Dissertation.Phase2.Signs.Veblen
