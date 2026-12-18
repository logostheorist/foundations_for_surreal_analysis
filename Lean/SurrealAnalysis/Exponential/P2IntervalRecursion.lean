import SurrealAnalysis.Exponential.P2ExpRecursion

/-! Uniform additive cuts on a convex domain. Each retained argument y
contributes f(y)+B(y,x,n) on the left and f(y)-B(x,y,n) on the right. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.IntervalRule
open Dissertation.SurdReview Dissertation.B025
open Dissertation.B060 (length)
open scoped Dissertation.Phase2.Cuesta
open Exponential (Map option_iff)

abbrev Step := Surreal.{u} → Surreal.{u} → ℕ → Surreal.{u}
def Mid (x y z : Surreal.{u}) := x < y ∧ y < z ∨ z < y ∧ y < x

structure Laws (D : Set Surreal.{u}) (B : Step.{u}) : Prop where
  convex : ∀ {x y z}, x ∈ D → z ∈ D → Mid x y z → y ∈ D
  cancel : ∀ {x y}, x ∈ D → y ∈ D → x ≠ y → ∀ n m, B x y n + B y x m < 0
  split : ∀ {x y z}, x ∈ D → y ∈ D → z ∈ D → Mid x y z → ∀ n,
    ∃ i j, B x z n ≤ B x y i + B y z j
  merge : ∀ {x y z}, x ∈ D → y ∈ D → z ∈ D → x ≠ y → y ≠ z → x ≠ z → ∀ n m,
    ∃ i, B x y n + B y z m ≤ B x z i

variable (D : Set Surreal.{u}) (B : Step.{u})
def slots (A : Sides.{u}) := (A.L ∪ A.R) ∩ D
def sides (f : Map.{u}) (x : Surreal) (A : Sides) : Sides.{u} :=
  ⟨{t | ∃ y ∈ slots D A, ∃ n, t = f y + B y x n},
   {t | ∃ y ∈ slots D A, ∃ n, t = f y - B x y n}⟩

def Good (f : Map.{u}) (x : Surreal) := Presents (sides D B f x (canonical x)) (f x)
def step (x : Surreal.{u}) (g : ∀ y, length y < length x → Surreal.{u}) :=
  Syntax.read (sides D B (fun y => if h : length y < length x then g y h else 0) x (canonical x))
open Ordinal _root_.Order in
def value : Map.{u} :=
  (InvImage.wf length wellFounded_lt).fix (C := fun _ => Surreal.{u}) (step D B)

theorem equation (x : Surreal.{u}) :
    value D B x = Syntax.read (sides D B (value D B) x (canonical x)) := by
  conv => lhs; unfold value; rw [WellFounded.fix_eq]
  let g := fun y => if _h : length y < length x then value D B y else 0
  have e (y) (m : y ∈ slots D (canonical x)) : g y = value D B y :=
    dif_pos (prior_shorter (option_iff.mp m.1))
  change Syntax.read (sides D B g x (canonical x)) = _
  congr 1
  unfold sides
  congr 1 <;> ext t <;> simp only [Set.mem_setOf_eq] <;>
    exact exists_congr fun y => and_congr_right fun h => by rw [e y h]

variable {D B} {x y z : Surreal.{u}} {A : Sides.{u}} {f : Map.{u}}

theorem bound (l : Laws D B) (a : x ∈ D) (b : y ∈ D) (ne : x ≠ y)
    (hx : Good D B f x) (hy : Good D B f y) (n : ℕ) : f x + B x y n < f y := by
  by_cases h : Prior x y
  · exact hy.1.1 _ ⟨x,⟨option_iff.mpr h,a⟩,n,rfl⟩
  by_cases k : Prior y x
  · exact (lt_sub_iff_add_lt.mp (hx.1.2 _ ⟨y,⟨option_iff.mpr k,b⟩,n,rfl⟩))
  obtain ⟨z,p,q,r⟩ := (Signs.lexicographic x y).mp ⟨ne,h,k⟩
  have c := l.convex a b r
  obtain ⟨i,j,e⟩ := l.split a c b r n
  have u := hx.1.2 _ ⟨z,⟨option_iff.mpr p,c⟩,i,rfl⟩
  have v := hy.1.1 _ ⟨z,⟨option_iff.mpr q,c⟩,j,rfl⟩
  linarith only [u,v,e]

theorem separated (l : Laws D B) (a : x ∈ D)
    (ih : ∀ y ∈ D, Prior y x → Good D B f y) : Separated (sides D B f x (canonical x)) := by
  rintro _ ⟨y,⟨h,b⟩,n,rfl⟩ _ ⟨z,⟨k,c⟩,m,rfl⟩
  have p := option_iff.mp h
  have q := option_iff.mp k
  by_cases eq : y = z
  · subst z
    linarith only [l.cancel b a p.2 n m]
  obtain ⟨i,e⟩ := l.merge b a c p.2 q.2.symm eq n m
  linarith only [e,bound l b c eq (ih y b p) (ih z c q) i]

open Ordinal _root_.Order in
theorem canonical_good (l : Laws D B) (a : x ∈ D) : Good D B (value D B) x := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    have s := separated l a (f := value D B) fun y b h => ih y (prior_shorter h) b
    let U := slots D (canonical x)
    have : Small.{u} (canonical x).L := (Cuesta.canonical_sets x).1
    have : Small.{u} (canonical x).R := (Cuesta.canonical_sets x).2
    have : Small.{u} U := small_subset (s := (canonical x).L ∪ (canonical x).R)
      (Set.inter_subset_left)
    have : Small.{u} (sides D B (value D B) x (canonical x)).L := by
      apply small_subset (s := Set.range fun i : U × ℕ => value D B i.1.val + B i.1.val x i.2)
      rintro _ ⟨y,m,n,rfl⟩
      exact ⟨(⟨y,m⟩,n),rfl⟩
    have : Small.{u} (sides D B (value D B) x (canonical x)).R := by
      apply small_subset (s := Set.range fun i : U × ℕ => value D B i.1.val - B x i.1.val i.2)
      rintro _ ⟨y,m,n,rfl⟩
      exact ⟨(⟨y,m⟩,n),rfl⟩
    obtain ⟨y,v,_⟩ := small_value s
    unfold Good
    exact ((equation D B x).trans (Syntax.read_eq v)).symm ▸ v

private theorem nearer (l : Laws D B) (a : x ∈ D) (p : Presents A x)
    (h : y ∈ slots D (canonical x)) : ∃ z ∈ slots D A, y = z ∨ Mid y z x := by
  have d := inverse_domination p
  rcases h with ⟨r|r,b⟩
  · obtain ⟨z,k,e⟩ := d.1 _ r
    rcases e.eq_or_lt with rfl|u
    · exact ⟨_,⟨.inl k,b⟩,.inl rfl⟩
    have m : Mid y z x := .inl ⟨u,p.1.1 _ k⟩
    exact ⟨_,⟨.inl k,l.convex b a m⟩,.inr m⟩
  obtain ⟨z,k,e⟩ := d.2 _ r
  rcases e.eq_or_lt with rfl|u
  · exact ⟨_,⟨.inr k,b⟩,.inl rfl⟩
  have m : Mid y z x := .inr ⟨p.1.2 _ k,u⟩
  exact ⟨_,⟨.inr k,l.convex b a m⟩,.inr m⟩

theorem uniform (l : Laws D B) (a : x ∈ D) (p : Presents A x) :
    Presents (sides D B (value D B) x A) (value D B x) := by
  have ne (y) (m : y ∈ slots D A) : y ≠ x :=
    m.1.elim (fun k => (p.1.1 _ k).ne) (fun k => (p.1.2 _ k).ne')
  apply cofinal_value (canonical_good l a)
  · constructor
    · rintro _ ⟨y,h,n,rfl⟩
      obtain ⟨z,k,rfl|u⟩ := nearer l a p h
      · exact ⟨_,⟨_,k,n,rfl⟩,le_rfl⟩
      obtain ⟨i,j,e⟩ := l.split h.2 k.2 a u n
      have v := bound l h.2 k.2 (u.elim (fun r => r.1.ne) (fun r => r.2.ne'))
        (canonical_good l h.2) (canonical_good l k.2) i
      exact ⟨_,⟨_,k,j,rfl⟩,by linarith only [v,e]⟩
    rintro _ ⟨y,h,n,rfl⟩
    obtain ⟨z,k,rfl|u⟩ := nearer l a p h
    · exact ⟨_,⟨_,k,n,rfl⟩,le_rfl⟩
    obtain ⟨i,j,e⟩ := l.split a k.2 h.2 (Or.symm u) n
    have v := bound l k.2 h.2 (u.elim (fun r => r.1.ne') (fun r => r.2.ne))
      (canonical_good l k.2) (canonical_good l h.2) j
    exact ⟨_,⟨_,k,i,rfl⟩,by linarith only [v,e]⟩
  constructor
  · rintro _ ⟨y,h,n,rfl⟩
    exact bound l h.2 a (ne _ h) (canonical_good l h.2) (canonical_good l a) n
  rintro _ ⟨y,h,n,rfl⟩
  exact lt_sub_iff_add_lt.mpr (bound l a h.2 (ne _ h).symm (canonical_good l a)
    (canonical_good l h.2) n)

end Dissertation.Phase2.Compounds.IntervalRule
