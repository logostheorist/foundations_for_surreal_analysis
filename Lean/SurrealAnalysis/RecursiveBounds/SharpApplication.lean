import SurrealAnalysis.RecursiveBounds.RecursiveSharpness

/-! Apply the existing Options theorem to the sharp example. Separately
test the special limit branch on a function activated across a set cut. -/
noncomputable section
universe u
namespace Dissertation.SurdReview.Sharp
open Ordinal Dissertation.B060 Dissertation.B045.Address
local notation "ι" => Ordinal.toSurreal

def prim (i : ULift.{u} (Option ℕ)) : Surreal.{u} → Surreal.{u} :=
  match i.down with
  | none => rightTerm 0
  | some n => gate n (c (n+1))

theorem prim_bound (i : ULift.{u} (Option ℕ)) : VR (prim i) ≤ ↑omega0 := by
  rcases i with ⟨_|n⟩
  · exact (right_rank 0).le
  · exact gate_rank n le_rfl

private theorem smallLeft (x : Surreal.{u}) : Small.{u} (canonical x).L := by
  let s := (canonical x).L
  let g : s → Set.Iio (length x) := fun y => ⟨length y.val,prior_shorter y.property.1⟩
  apply small_of_injective (f := g)
  intro a b e
  exact Subtype.ext (prefix_unique a.property.1.1 b.property.1.1 (congrArg Subtype.val e))

theorem realizes : Nonempty (Options prim.{u} f) := by
  letI := smallLeft.{u}
  let I := fun x : Surreal.{u} => Option (ℕ × Shrink.{u} (canonical x).L)
  let val := fun x (i : I x) => match i with
    | none => ι (c 0)
    | some (n,j) => option x ((equivShrink.{u} (canonical x).L).symm j).val n
  have member (x) (i : I x) : val x i ∈ (output x (canonical x)).L := by
    rcases i with _|⟨n,j⟩
    · exact .inl rfl
    · exact .inr ⟨n,_,((equivShrink.{u} (canonical x).L).symm j).property,rfl⟩
  refine ⟨⟨I,fun _ => PEmpty,val,(fun _ j => nomatch j),?_,(fun _ j => nomatch j),
    fun x i => (recursive_cut (canonical_presents x)).1.1 _ (member x i),
    (fun _ j => nomatch j),?_⟩⟩
  · intro x i
    rcases i with _|⟨n,j⟩
    · exact Value.apply (G := prim) ⟨none⟩ Value.input
    · let y := (equivShrink.{u} (canonical x).L).symm j
      change Value prim f x (option x y.val n)
      unfold option
      split
      · rw [← _root_.zero_sub,← sub_self x]
        exact Value.apply (G := prim) ⟨some n⟩ (.sub (.sub .input .input)
          (.call (prior_shorter y.property.1)))
      · rw [← sub_self x]
        exact .sub .input .input
  · intro x t h _
    apply (recursive_cut (canonical_presents x)).2 t
    refine ⟨?_,fun _ a => False.elim a⟩
    rintro _ (rfl|⟨n,y,hy,rfl⟩)
    · exact h none
    · simpa only [val,Equiv.symm_apply_apply] using
        h (some (n,equivShrink.{u} _ ⟨y,hy⟩))

theorem sharp_both (field : ∀ g, FieldBounds (phi ((omega0.{u}+1)+1) g)) :
    VR f.{u} = ↑((omega0+1)+1) ∧ BVR f.{u} = ↑((omega0+1)+1) := by
  obtain ⟨o⟩ := realizes.{u}
  have h := option_growth o field prim_bound
  exact ⟨sharp,h.2.antisymm (sharp.symm.trans_le h.1)⟩

end Dissertation.SurdReview.Sharp

namespace Dissertation.SurdReview.LimitTest
open Ordinal Dissertation.B060
local notation "ι" => Ordinal.toSurreal

def outside (x : Surreal.{u}) := ∀ a < eps 0, ι a ≤ x

open scoped Classical in
def g (x : Surreal.{u}) : Surreal.{u} :=
  if outside x then ι (phi omega0 0) else 0

theorem off {x : Surreal.{u}} (hx : length x < eps 0) : g x = 0 := by
  have l : IsLimit (eps.{u} 0) := by
    rw [← eps_omega_fixed]
    exact isLimit_opow_left isLimit_omega0 (phi_pos zero_lt_one 0).ne'
  have h : ¬ outside x := fun p =>
    (Order.lt_succ _).not_le (toSurreal.le_iff_le.mp
      ((p _ (l.succ_lt hx)).trans (le_length x)))
  exact if_neg h

theorem at_boundary : g (ι (eps.{u} 0)) = ι (phi omega0 0) :=
  if_pos (fun _ h => toSurreal.monotone h.le)

theorem all_tests (a : Ordinal.{u}) (x : Surreal.{u}) (hx : length x < eps a) :
    length (g x) < phi omega0 a := by
  rcases (Ordinal.zero_le a).eq_or_lt with e|p
  · subst a
    rw [off hx,length_zero]
    exact phi_pos omega0_pos _
  · unfold g
    split
    · rw [length_ordinal]
      exact (phi_normal _).strictMono p
    · rw [length_zero]
      exact phi_pos omega0_pos _

theorem failed : ¬ Preserves g.{u} (phi omega0 0) := by
  have l : eps.{u} 0 < phi omega0 0 :=
    ((phi_normal 1).strictMono (phi_pos omega0_pos 0)).trans_eq (phi_fixed one_lt_omega0 _)
  intro h
  have t := h (ι (eps 0)) (by rwa [length_ordinal])
  rw [at_boundary,length_ordinal] at t
  exact lt_irrefl _ t

theorem exact_rank : VR g.{u} = ↑omega0 := by
  have h : Bound g.{u} omega0 := fun a x hx =>
    ((rho_le_length _).trans_lt (all_tests a x hx)).trans_le (phi_index_mono a (Order.le_succ _))
  apply vr_eq_of_bound_and_witness (gamma := 1) h
  apply rank_eq_of_least
  refine ⟨h 1,?_⟩
  intro b hb
  by_contra! l
  have v := hb (ι (eps 0)) (by rw [length_ordinal]; exact (phi_normal 1).strictMono zero_lt_one)
  have t := length_lt_of_rho_lt (height_fixed _ _) v
  rw [at_boundary,length_ordinal] at t
  have d := isLimit_omega0.succ_lt l
  exact t.not_le (((phi_normal (b+1)).monotone
    (one_lt_phi omega0_pos (0:Ordinal.{u})).le).trans_eq (phi_fixed d 0))

open scoped Classical

def flag (x : Surreal.{u}) : Surreal.{u} := if outside x then ι 1 else 0

theorem flag_cut (x : Surreal.{u}) :
    Presents ⟨{z | ∃ a < eps 0, z = if ι a ≤ x then (-1:Surreal.{u}) else 0},∅⟩
      (ι 1 - flag x) := by
  by_cases h : outside x
  · rw [flag,if_pos h,_root_.sub_self]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,fun _ _ => ?_⟩
    · rintro _ ⟨a,l,rfl⟩
      rw [if_pos (h a l)]
      exact neg_lt_zero.mpr zero_lt_one
    · rw [length_zero]; exact Ordinal.zero_le _
  rw [flag,if_neg h,_root_.sub_zero]
  refine ⟨⟨?_,fun _ e => False.elim e⟩,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    have p : 0 < ι (1:Ordinal.{u}) := by
      rw [← B049.emb_zero]; exact toSurreal.strictMono zero_lt_one
    split
    · exact (neg_lt_zero.mpr zero_lt_one).trans p
    · exact p
  · intro y hy
    unfold outside at h
    push_neg at h
    obtain ⟨a,l,r⟩ := h
    have pos := hy.1 0 ⟨a,l,(if_neg r.not_le).symm⟩
    rw [length_ordinal]
    rw [← Ordinal.succ_zero]
    apply Order.succ_le_iff.mpr
    apply toSurreal.lt_iff_lt.mp
    rw [B049.emb_zero]
    exact pos.trans_le (le_length y)

theorem flag_rank : BVR flag.{u} = 0 := by
  apply le_antisymm _ bot_le
  apply (uniform_iff _ 0).mpr
  intro a x _
  unfold flag
  split
  · rw [length_ordinal]; exact one_lt_phi (Ordinal.succ_pos _) _
  · rw [length_zero]; exact phi_pos (Ordinal.succ_pos _) _

theorem missed :
    (∃ y : Surreal.{u}, length y < eps 1 ∧ flag y ≠ 0) ∧
    ¬ ∃ y : Surreal.{u}, length y < eps 0 ∧ flag y ≠ 0 := by
  have h : outside (ι (eps.{u} 0)) := fun _ l => toSurreal.monotone l.le
  constructor
  · refine ⟨ι (eps 0),?_,?_⟩
    · rw [length_ordinal]; exact (phi_normal 1).strictMono zero_lt_one
    · rw [flag,if_pos h,← B049.emb_zero]
      exact (toSurreal.strictMono zero_lt_one).ne'
  rintro ⟨y,l,n⟩
  have p := of_not_not (show ¬¬outside y from fun t => n (if_neg t))
  have e := off l
  rw [g,if_pos p,← B049.emb_zero] at e
  exact (toSurreal.strictMono (phi_pos omega0_pos 0)).ne' e

end Dissertation.SurdReview.LimitTest
