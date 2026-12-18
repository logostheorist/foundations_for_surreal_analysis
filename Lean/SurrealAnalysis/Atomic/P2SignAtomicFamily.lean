import SurrealAnalysis.Exponential.P2SignGDyadic
import SurrealAnalysis.AtomicHeights.AtomicTraces

/-! Common construction for the exp-log classes and levels.
The operators act only on the positive infinite cone. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Dissertation.B025 (Extends Separated stage_small small_value simplest canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
local notation "ι" => Ordinal.toSurreal

def Large (x : Surreal.{u}) := ∀ n : ℕ, low n < x

theorem Large.pos {x : Surreal.{u}} (p : Large x) : 0 < x := low_zero ▸ p 0

theorem Large.above {x y : Surreal.{u}} (p : Large x) (q : x ≤ y) : Large y :=
  fun i => (p i).trans_le q

structure Family (I : Type) where
  base : ℕ → Surreal.{u}
  up : I → Unary.{u}
  down : I → Unary.{u}
  finite : ∀ n, ∃ m, base n ≤ low m
  cofinal : ∀ m, ∃ n, low m ≤ base n
  rise : ∀ i x, Large x → Large (up i x)
  fall : ∀ i x, Large x → Large (down i x)
  mono : ∀ i x y, Large x → Large y → x ≤ y → up i x ≤ up i y
  adj : ∀ i x y, Large x → Large y → (up i x < y ↔ x < down i y)
  init : ∀ x, Large x → ∃ i, x ≤ up i x
  comp : ∀ i j x, Large x → ∃ k, up i (up j x) ≤ up k x

namespace Family
variable {I : Type} (F : Family.{u} I)
variable {x y z : Surreal.{u}} {A : Sides.{u}} {f : Unary.{u}}

def Far (x y : Surreal.{u}) := ∀ i, F.up i x < y
def Reaches (x y : Surreal.{u}) := ∃ i, x ≤ F.up i y
def Same (x y : Surreal.{u}) := F.Reaches x y ∧ F.Reaches y x

theorem far_lt (p : Large x) (w : F.Far x y) : x < y := by
  obtain ⟨i,s⟩ := F.init x p
  exact s.trans_lt (w i)

theorem far_down (p : Large x) (q : Large y) :
    F.Far x y ↔ ∀ i, x < F.down i y :=
  forall_congr' fun i => F.adj i _ _ p q

theorem reaches_trans (p : Large y) (q : Large z)
    (l : F.Reaches x y) (r : F.Reaches y z) : F.Reaches x z := by
  obtain ⟨i,t⟩ := l
  obtain ⟨j,w⟩ := r
  obtain ⟨k,v⟩ := F.comp i j z q
  exact ⟨k,t.trans ((F.mono _ _ _ p (F.rise _ _ q) w).trans v)⟩

theorem far_iff : F.Far x y ↔ ¬ F.Reaches y x := by
  simp [Far,Reaches]

theorem far_step (p : Large x) (w : F.Far x y) (i : I) : F.Far (F.up i x) y := by
  intro j
  obtain ⟨k,t⟩ := F.comp j i _ p
  exact t.trans_lt (w k)

theorem same_refl (p : Large x) : F.Same x x := ⟨F.init _ p,F.init _ p⟩

theorem same_symm (w : F.Same x y) : F.Same y x := And.symm w

theorem same_trans (p : Large x) (q : Large y) (r : Large z)
    (l : F.Same x y) (s : F.Same y z) : F.Same x z :=
  ⟨F.reaches_trans q r l.1 s.1,F.reaches_trans q p s.2 l.2⟩

theorem lower_base (p : Large x) (n : ℕ) : F.base n < x := by
  obtain ⟨m,t⟩ := F.finite n
  exact t.trans_lt (p m)

theorem down_mono (i : I) (p : Large x) (q : Large y) (w : x ≤ y) :
    F.down i x ≤ F.down i y := by
  by_contra! h
  have v := (F.adj i _ _ (F.fall i y q) p).mpr h
  exact lt_irrefl _ ((F.adj i _ _ (F.fall i y q) q).mp (v.trans_le w))

def vals (u : I → Unary.{u}) (f : Unary.{u}) (s : Set Surreal.{u}) :=
  {z | ∃ a ∈ s, ∃ i, z = u i (f a)}

def cut (f : Unary.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨Set.range F.base ∪ vals F.up f A.L,vals F.down f A.R⟩

theorem vals_small (u : I → Unary.{u}) (f : Unary.{u})
    (s : Set Surreal.{u}) [Small.{u} s] : Small.{u} (vals u f s) := by
  have e : vals u f s = Set.range (fun p : I × s => u p.1 (f p.2.val)) := by
    ext z
    exact ⟨fun ⟨a,t,i,h⟩ => ⟨⟨i,⟨a,t⟩⟩,h.symm⟩,fun ⟨p,h⟩ => ⟨_,p.2.property,_,h.symm⟩⟩
  rw [e]
  exact small_range _

def wf : WellFounded (fun x y : Surreal.{u} => length x < length y) :=
  InvImage.wf length wellFounded_lt

open scoped Classical in
def step (x : Surreal.{u}) (prev : ∀ y, length y < length x → Surreal.{u}) :=
  Compounds.Syntax.read (F.cut (fun y => if h : length y < length x then prev y h else 0)
    (canonical x))

def rep : Unary.{u} := wf.fix (C := fun _ => Surreal.{u}) F.step

theorem vals_eq (u : I → Unary.{u}) (f g : Unary.{u}) (s : Set Surreal.{u})
    (p : ∀ y ∈ s, f y = g y) : vals u f s = vals u g s := by
  ext z
  exact ⟨fun ⟨a,t,i,h⟩ => ⟨a,t,i,by rw [← p a t]; exact h⟩,
    fun ⟨a,t,i,h⟩ => ⟨a,t,i,by rw [p a t]; exact h⟩⟩

theorem rep_eq (x : Surreal.{u}) : F.rep x = Compounds.Syntax.read (F.cut F.rep (canonical x)) := by
  conv => lhs; rw [rep,WellFounded.fix_eq,step]
  apply congrArg Compounds.Syntax.read
  unfold cut
  rw [vals_eq F.up _ F.rep _ (fun _ t => by rw [dif_pos (prior_shorter t.1)]; rfl),
    vals_eq F.down _ F.rep _ (fun _ t => by rw [dif_pos (prior_shorter t.1)]; rfl)]

def Good (x : Surreal.{u}) := Presents (F.cut F.rep (canonical x)) (F.rep x)

theorem infinite (w : F.Good x) : Large (F.rep x) := by
  intro n
  obtain ⟨m,t⟩ := F.cofinal n
  exact t.trans_lt (w.1.1 _ (.inl ⟨m,rfl⟩))

theorem close_far (h : x < y) (p : Prior x y ∨ Prior y x)
    (a : F.Good x) (b : F.Good y) : F.Far (F.rep x) (F.rep y) := by
  rcases p with p|p
  · exact fun i => b.1.1 _ (.inr ⟨_,⟨p,h⟩,i,rfl⟩)
  exact (F.far_down (F.infinite a) (F.infinite b)).mpr
    (fun i => a.1.2 _ ⟨_,⟨p,h⟩,i,rfl⟩)

theorem local_far (h : x < y) (a : F.Good x) (b : F.Good y)
    (prior : ∀ z, Prior z x → F.Good z) : F.Far (F.rep x) (F.rep y) := by
  by_cases p : Prior x y ∨ Prior y x
  · exact F.close_far h p a b
  obtain ⟨z,p,q,d|d⟩ := (lexicographic x y).mp
    ⟨h.ne,fun r => p (.inl r),fun r => p (.inr r)⟩
  · have c := prior _ p
    have e := F.far_lt (F.infinite c) (F.close_far d.2 (.inl q) c b)
    exact fun i => (F.close_far d.1 (.inr p) a c i).trans e
  exact False.elim (h.asymm (d.1.trans d.2))

theorem good (x : Surreal.{u}) : F.Good x := by
  induction x using wf.induction with
  | h x ih =>
    let A := F.cut F.rep (canonical x)
    have sep : Separated A := by
      rintro _ (⟨n,rfl⟩|⟨a,l,i,rfl⟩) _ ⟨b,r,j,rfl⟩
      · exact F.lower_base (F.fall _ _ (F.infinite (ih _ (prior_shorter r.1)))) _
      have p := ih _ (prior_shorter l.1)
      have q := ih _ (prior_shorter r.1)
      have t := F.local_far (l.2.trans r.2) p q
        (fun _ u => ih _ ((prior_shorter u).trans (prior_shorter l.1)))
      exact (F.far_down (F.rise _ _ (F.infinite p)) (F.infinite q)).mp
        (F.far_step (F.infinite p) t i) j
    letI : Small.{u} (canonical x).L := stage_small _ (length x) (fun _ t => prior_shorter t.1)
    letI : Small.{u} (canonical x).R := stage_small _ (length x) (fun _ t => prior_shorter t.1)
    letI : Small.{u} (vals F.up F.rep (canonical x).L) := vals_small _ _ _
    letI : Small.{u} A.L := small_union _ _
    letI : Small.{u} A.R := vals_small _ _ _
    obtain ⟨z,t,_⟩ := small_value sep
    have e := (F.rep_eq x).trans (Compounds.Syntax.read_eq t)
    change Presents A (F.rep x)
    exact e.symm ▸ t

end Family
end Dissertation.Phase2.Signs.Atomic
