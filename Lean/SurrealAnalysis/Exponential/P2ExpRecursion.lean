import SurrealAnalysis.Exponential.P2ExpTaylor

/-! Build the candidate directly on canonical presentations. Both sides
use the same positive Taylor factors, with reversed arguments on the right. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Dissertation.B060 (length)
open scoped Dissertation.Phase2.Cuesta

def weight (d : Surreal.{u}) (n : ℕ) := if 0 ≤ d then T d n else T d (2*n+1)

def factors (d : Surreal.{u}) := {w | 0 < w ∧ ∃ n, w = weight d n}

/-- Purely finite-polynomial obligations. The indices in the product and
factorization estimates need not agree. No recursive map occurs here. -/
structure TaylorBounds : Prop where
  cancel : ∀ {d a b : Surreal.{u}}, d ≠ 0 → a ∈ factors d → b ∈ factors (-d) → a*b < 1
  merge : ∀ {d e a b : Surreal.{u}}, d+e ≠ 0 → a ∈ factors d → b ∈ factors e →
    ∃ c ∈ factors (d+e), a*b ≤ c
  split : ∀ {d e c : Surreal.{u}}, (0 < d ∧ 0 < e) ∨ (d < 0 ∧ e < 0) →
    c ∈ factors (d+e) → ∃ a ∈ factors d, ∃ b ∈ factors e, c ≤ a*b

abbrev Map := Surreal.{u} → Surreal.{u}

def sides (f : Map.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | z = 0 ∨ ∃ y ∈ A.L ∪ A.R, ∃ w ∈ factors (x-y), z = f y * w},
   {z | ∃ y ∈ A.L ∪ A.R, ∃ w ∈ factors (y-x), z = f y / w}⟩

variable {x y z : Surreal.{u}} {A : Sides.{u}} {f : Map.{u}}

theorem sides_eq (p : Presents A x) : sides f x A = original f x A := by
  have pos {d : Surreal.{u}} (h : 0 < d) (n : ℕ) : T d n ∈ factors d :=
    ⟨zero_lt_one.trans_le (at_least_one h.le n),n,(if_pos h.le).symm⟩
  have neg {d : Surreal.{u}} (h : d < 0) (n : ℕ) (k : 0 < T d (2*n+1)) :
      T d (2*n+1) ∈ factors d := ⟨k,n,(if_neg h.not_le).symm⟩
  unfold sides original
  congr 1
  · ext t
    constructor
    · rintro (rfl|⟨a,h|h,w,⟨v,n,rfl⟩,rfl⟩)
      · exact .inl (.inl rfl)
      · exact .inl (.inr ⟨a,h,n,by rw [weight,if_pos (sub_nonneg.mpr (p.1.1 _ h).le)]⟩)
      · rw [weight,if_neg (sub_neg.mpr (p.1.2 _ h)).not_le] at v ⊢
        exact .inr ⟨a,h,n,v,rfl⟩
    rintro ((rfl|⟨a,h,n,rfl⟩)|⟨a,h,n,v,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨a,.inl h,_,pos (sub_pos.mpr (p.1.1 _ h)) n,rfl⟩
    exact .inr ⟨a,.inr h,_,neg (sub_neg.mpr (p.1.2 _ h)) n v,rfl⟩
  ext t
  constructor
  · rintro ⟨a,h|h,w,⟨v,n,rfl⟩,rfl⟩
    · rw [weight,if_neg (sub_neg.mpr (p.1.1 _ h)).not_le] at v ⊢
      exact .inr ⟨a,h,n,v,rfl⟩
    exact .inl ⟨a,h,n,by rw [weight,if_pos (sub_nonneg.mpr (p.1.2 _ h).le)]⟩
  rintro (⟨a,h,n,rfl⟩|⟨a,h,n,v,rfl⟩)
  · exact ⟨a,.inr h,_,pos (sub_pos.mpr (p.1.2 _ h)) n,rfl⟩
  exact ⟨a,.inl h,_,neg (sub_neg.mpr (p.1.1 _ h)) n v,rfl⟩

def Good (f : Map.{u}) (x : Surreal.{u}) := Presents (sides f x (canonical x)) (f x)

theorem Good.pos (h : Good f x) : 0 < f x := h.1.1 _ (.inl rfl)

theorem option_iff : y ∈ (canonical x).L ∪ (canonical x).R ↔ Prior y x := by
  constructor
  · rintro (h|h) <;> exact h.1
  intro h
  exact (lt_or_gt_of_ne h.2).imp (fun l => ⟨h,l⟩) (fun l => ⟨h,l⟩)

def stepValue (x : Surreal.{u}) (g : ∀ y, length y < length x → Surreal.{u}) :=
  Syntax.read (sides (fun y => if h : length y < length x then g y h else 0) x (canonical x))

open Ordinal _root_.Order in
def candidate : Map.{u} :=
  (InvImage.wf length wellFounded_lt).fix (C := fun _ => Surreal.{u}) stepValue

theorem candidate_eq (x : Surreal.{u}) :
    candidate x = Syntax.read (sides candidate x (canonical x)) := by
  conv => lhs; unfold candidate; rw [WellFounded.fix_eq]
  let g := fun y => if _h : length y < length x then candidate y else 0
  have e (y) (m : y ∈ (canonical x).L ∪ (canonical x).R) : g y = candidate y :=
    dif_pos (prior_shorter (option_iff.mp m))
  change Syntax.read (sides g x (canonical x)) = _
  congr 1
  unfold sides
  congr 1 <;> ext t <;> simp only [Set.mem_setOf_eq]
  · apply or_congr_right
    exact exists_congr fun y => and_congr_right fun h => by rw [e y h]
  exact exists_congr fun y => and_congr_right fun h => by rw [e y h]

theorem good_of_separated (h : Separated (sides candidate x (canonical x))) :
    Good candidate x := by
  let U := (canonical x).L ∪ (canonical x).R
  have p := Eval.canonical_input (fun _ : Fin 1 => x)
  have : Small.{u} (canonical x).L := p.2.1 0
  have : Small.{u} (canonical x).R := p.2.2 0
  have : Small.{u} U := small_union _ _
  have : Small.{u} (sides candidate x (canonical x)).L := by
    apply small_subset (s := insert 0 (Set.range fun i : U × ℕ =>
      candidate i.1.val * weight (x-i.1.val) i.2))
    rintro _ (rfl|⟨a,m,_,⟨_,n,rfl⟩,rfl⟩)
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨(⟨a,m⟩,n),rfl⟩
  have : Small.{u} (sides candidate x (canonical x)).R := by
    apply small_subset (s := Set.range fun i : U × ℕ =>
      candidate i.1.val / weight (i.1.val-x) i.2)
    rintro _ ⟨a,m,_,⟨_,n,rfl⟩,rfl⟩
    exact ⟨(⟨a,m⟩,n),rfl⟩
  obtain ⟨y,v,_⟩ := small_value h
  unfold Good
  exact (candidate_eq x |>.trans (Syntax.read_eq v)).symm ▸ v

end Dissertation.Phase2.Compounds.Exponential
