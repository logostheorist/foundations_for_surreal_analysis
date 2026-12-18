import SurrealAnalysis.Uniformity.ConsequencesOfCuts

/-! B030. Only the germ of a function on a punctured interval is used.
An extension outside that interval can be arbitrary. -/
noncomputable section
universe u
namespace Dissertation.CutReview
open Dissertation.B025 Dissertation.SurdReview
variable {f : Surreal.{u} → Surreal.{u}} {a : Surreal.{u}} {G : Sides.{u}}

def Near (a d x : Surreal.{u}) := 0 < |x-a| ∧ |x-a| < d

theorem near_nonempty {d : Surreal.{u}} (a : Surreal.{u}) (hd : 0 < d) :
    ∃ x, Near a d x := by
  obtain ⟨w,l,r⟩ := dense hd
  exact ⟨w+a, by simpa only [Near,add_sub_cancel_right,abs_of_pos l] using And.intro l r⟩

def Approaches (f : Surreal.{u} → Surreal.{u}) (a : Surreal.{u}) (G : Sides.{u}) :=
  ∀ l ∈ G.L, ∀ r ∈ G.R, ∃ d > 0, ∀ x, Near a d x → l < f x ∧ f x < r

def CauchyAt (f : Surreal.{u} → Surreal.{u}) (a : Surreal.{u}) :=
  ∀ ε > 0, ∃ d > 0, ∀ x y, Near a d x → Near a d y → |f x - f y| < ε

def Narrow (G : Sides.{u}) := ∀ ε > 0, ∃ l ∈ G.L, ∃ r ∈ G.R, r - l < ε

theorem bracket_criterion (g : OrdinaryGap G) (h : Approaches f a G) :
    CauchyAt f a ↔ Narrow G := by
  constructor
  · intro c ε he
    obtain ⟨w,hw,wt⟩ := dense he
    obtain ⟨e,ep,et⟩ := dense (lt_min hw (sub_pos.mpr wt))
    have small : e + e < ε := by
      have l := (lt_min_iff.mp et)
      exact (add_lt_add l.2 l.1).trans_eq (sub_add_cancel ε w)
    obtain ⟨d,hd,hc⟩ := c e ep
    obtain ⟨y,hy⟩ := near_nonempty a hd
    have meet (l) (hl : l ∈ G.L) (r) (hr : r ∈ G.R) :
        ∃ x, l < f x ∧ f x < r ∧ |f x - f y| < e := by
      obtain ⟨t,ht,u⟩ := h l hl r hr
      obtain ⟨x,xp,xs⟩ := near_nonempty a (lt_min hd ht)
      obtain ⟨m,n⟩ := lt_min_iff.mp xs
      exact ⟨x,(u x ⟨xp,n⟩).1,(u x ⟨xp,n⟩).2,hc x y ⟨xp,m⟩ hy⟩
    obtain ⟨l₀,hl⟩ := g.2.2.1
    obtain ⟨r₀,hr⟩ := g.2.2.2.1
    refine ⟨f y - e,?_,f y + e,?_,?_⟩
    · refine (g.2.1 _).resolve_right (fun hr' => ?_)
      obtain ⟨x,_,v,k⟩ := meet l₀ hl _ hr'
      have b := (abs_lt.mp k).1
      linarith
    · refine (g.2.1 _).resolve_left (fun hl' => ?_)
      obtain ⟨x,v,_,k⟩ := meet _ hl' r₀ hr
      have b := (abs_lt.mp k).2
      linarith
    · linarith
  · intro n ε he
    obtain ⟨l,hl,r,hr,u⟩ := n ε he
    obtain ⟨d,hd,k⟩ := h l hl r hr
    refine ⟨d,hd,fun x y hx hy => ?_⟩
    rw [abs_sub_lt_iff]
    exact ⟨(sub_lt_sub (k x hx).2 (k y hy).1).trans u,
      (sub_lt_sub (k y hy).2 (k x hx).1).trans u⟩

/-- A uniform positive shift preserving the lower class rules out Cauchy approach. -/
theorem wide_gap (g : OrdinaryGap G) (h : Approaches f a G) {w : Surreal.{u}}
    (p : 0 < w) (shift : ∀ l ∈ G.L, l + w ∈ G.L) : ¬ CauchyAt f a := by
  intro c
  obtain ⟨l,hl,r,hr,n⟩ := (bracket_criterion g h).mp c w p
  exact (g.1 _ (shift l hl) _ hr).not_le (sub_lt_iff_lt_add'.mp n).le

def infinityCut : Sides.{u} :=
  ⟨{x | ∃ n : ℕ, x ≤ n}, {x | ∀ n : ℕ, (n : Surreal) < x}⟩

theorem infinity_gap : OrdinaryGap infinityCut.{u} := by
  refine ⟨?_,?_,⟨0,0,(Nat.cast_zero).ge⟩,⟨Ordinal.toSurreal Ordinal.omega0,finite_lt⟩,?_,?_⟩
  · rintro x ⟨n,b⟩ y h
    exact b.trans_lt (h n)
  · intro t
    exact or_iff_not_imp_left.mpr fun p n => lt_of_not_ge fun l => p ⟨n,l⟩
  · rintro ⟨x,⟨n,h⟩,b⟩
    have v : ((n+1 : ℕ) : Surreal.{u}) ≤ x := b ⟨_,le_rfl⟩
    rw [Nat.cast_succ] at v
    exact (lt_add_one _).not_le (v.trans h)
  · rintro ⟨x,h,b⟩
    have w : x - 1 ∈ infinityCut.R := by
      intro n
      rw [lt_sub_iff_add_lt,← Nat.cast_succ]
      exact h (n+1)
    exact (sub_lt_self x zero_lt_one).not_le (b w)

theorem infinity_not_cauchy (h : Approaches f a infinityCut) : ¬ CauchyAt f a := by
  apply wide_gap infinity_gap h zero_lt_one
  rintro l ⟨n,b⟩
  exact ⟨n+1,by rw [Nat.cast_succ]; exact add_le_add_right b _⟩
end Dissertation.CutReview
