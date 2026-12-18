import SurrealAnalysis.Initial.P2CuestaDivisible

/-! Divisible ordered embeddings. A partial embedding is an additive subgroup
of the product. The sign condition encodes preservation and reflection of ≤. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
variable {A : Type u} [LinearOrderedAddCommGroup A]

def Image (P : AddSubgroup (A × Surreal.{u})) : AddSubgroup Surreal.{u} :=
  P.map (AddMonoidHom.snd _ _)

def Coherent (P : AddSubgroup (A × Surreal.{u})) :=
  ∀ p ∈ P, (0 ≤ p.1 ↔ 0 ≤ p.2)

structure Partial (P : AddSubgroup (A × Surreal.{u})) : Prop where
  order : Coherent P
  div : Divisible (P : Set (A × Surreal))
  init : Initial (Image P)

variable {P : AddSubgroup (A × Surreal.{u})} {p q : A × Surreal.{u}}

theorem image_mem : y ∈ Image P ↔ ∃ a, (a,y) ∈ P := by
  constructor
  · rintro ⟨⟨a,b⟩,m,e⟩
    change b = y at e
    exact ⟨a,e ▸ m⟩
  · rintro ⟨a,m⟩
    exact ⟨_,m,rfl⟩

theorem Coherent.compare (h : Coherent P) (m : p ∈ P) (k : q ∈ P) :
    p.1 ≤ q.1 ↔ p.2 ≤ q.2 := by
  simpa only [Prod.fst_sub,Prod.snd_sub,sub_nonneg] using h _ (P.sub_mem k m)

theorem Coherent.strict (h : Coherent P) (m : p ∈ P) (k : q ∈ P) :
    p.1 < q.1 ↔ p.2 < q.2 := by
  rw [← not_le,← not_le,h.compare k m]

theorem Coherent.single (h : Coherent P) (m : p ∈ P) (k : q ∈ P) (e : p.1 = q.1) :
    p.2 = q.2 := le_antisymm ((h.compare m k).1 e.le) ((h.compare k m).1 e.ge)

theorem Coherent.small (h : Coherent P) : Small.{u} P := by
  apply small_of_injective (f := fun p : P => p.val.1)
  intro a b e
  exact Subtype.ext (Prod.ext e (h.single a.property b.property e))

theorem smul_sign {B : Type*} [LinearOrderedAddCommGroup B] (b : B) {n : ℤ} (hn : 0 < n) :
    0 ≤ n • b ↔ 0 ≤ b := by
  refine ⟨?_,fun h => zsmul_nonneg h hn.le⟩
  intro h
  by_contra! l
  have k := zsmul_pos (neg_pos.2 l) hn
  rw [zsmul_neg,neg_pos] at k
  exact k.not_le h

theorem smul_sign_neg {B : Type*} [LinearOrderedAddCommGroup B] (b : B) {n : ℤ} (hn : n < 0) :
    0 ≤ n • b ↔ b ≤ 0 := by
  simpa only [zsmul_neg,neg_zsmul,neg_neg,neg_nonneg] using smul_sign (-b) (neg_pos.2 hn)

theorem hull_order (h : Coherent P) : Coherent (hull P) := by
  rintro ⟨a,x⟩ ⟨n,hn,m⟩
  have k : 0 ≤ n • a ↔ 0 ≤ n • x := h _ m
  rcases lt_or_gt_of_ne hn with l|l
  · have r : 0 ≤ -n • a ↔ 0 ≤ -n • x := h _ (show -n • (a,x) ∈ P by
      rw [neg_zsmul]; exact P.neg_mem m)
    rwa [smul_sign _ (neg_pos.2 l),smul_sign _ (neg_pos.2 l)] at r
  · rwa [smul_sign _ l,smul_sign _ l] at k

theorem pair_divisible (d : DivisibleGroup A) : DivisibleGroup (A × Surreal.{u}) := by
  rintro n hn ⟨a,x⟩
  obtain ⟨b,rfl⟩ := d n hn a
  obtain ⟨y,rfl⟩ := divisible n hn x
  exact ⟨(b,y),rfl⟩

theorem image_divisible (d : Divisible (P : Set (A × Surreal))) : Divisible (Image P : Set Surreal) := by
  intro n hn x k
  obtain ⟨a,m⟩ := image_mem.1 k
  obtain ⟨b,h,e⟩ := d n hn _ m
  exact ⟨b.2,⟨b,h,rfl⟩,congrArg Prod.snd e⟩

def sides (P : AddSubgroup (A × Surreal.{u})) (a : A) : Sides.{u} :=
  ⟨{x | ∃ t < a, (t,x) ∈ P},{x | ∃ t > a, (t,x) ∈ P}⟩

theorem presents_step (h : Coherent P) (a : A) :
    ∃! x, Presents (sides P a) x := by
  have := h.small
  let S := Prod.snd '' (P : Set (A × Surreal))
  have l : (sides P a).L ⊆ S := fun _ ⟨_,_,m⟩ => ⟨_,m,rfl⟩
  have r : (sides P a).R ⊆ S := fun _ ⟨_,_,m⟩ => ⟨_,m,rfl⟩
  have : Small.{u} S := by unfold S; infer_instance
  have : Small.{u} (sides P a).L := small_of_injective (Set.inclusion_injective l)
  have : Small.{u} (sides P a).R := small_of_injective (Set.inclusion_injective r)
  apply small_value
  rintro _ ⟨t,i,k⟩ _ ⟨b,j,m⟩
  exact (h.strict k m).1 (i.trans j)

/-- A proper cut extension matches the strict comparisons in both directions. -/
theorem step_compare {a b : A} (new : ¬ ∃ y, (a,y) ∈ P)
    (k : Presents (sides P a) x) (m : (b,y) ∈ P) :
    (0 ≤ a+b ↔ 0 ≤ x+y) ∧ (a+b ≤ 0 ↔ x+y ≤ 0) := by
  rcases lt_trichotomy a (-b) with l|e|l
  · have r : x < -y := k.1.2 _ ⟨_,l,P.neg_mem m⟩
    rw [lt_neg_iff_add_neg] at r l
    exact ⟨iff_of_false l.not_le r.not_le,iff_of_true l.le r.le⟩
  · exact False.elim (new ⟨-y,by rw [e]; exact P.neg_mem m⟩)
  · have r : -y < x := k.1.1 _ ⟨_,l,P.neg_mem m⟩
    rw [neg_lt_iff_pos_add] at r l
    exact ⟨iff_of_true l.le r.le,iff_of_false l.not_le r.not_le⟩

def adjoin (P : AddSubgroup (A × Surreal.{u})) (p : A × Surreal.{u}) :
    AddSubgroup (A × Surreal.{u}) where
  carrier := {r | ∃ q ∈ P, ∃ n : ℤ, n • p + q = r}
  zero_mem' := ⟨0,P.zero_mem,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨q,h,n,rfl⟩ ⟨r,k,m,rfl⟩
    exact ⟨_,P.add_mem h k,n+m,by rw [add_zsmul,add_add_add_comm]⟩
  neg_mem' := by
    rintro _ ⟨q,h,n,rfl⟩
    exact ⟨_,P.neg_mem h,-n,by rw [neg_zsmul,neg_add]⟩

theorem adjoin_order {a : A} (h : Partial P) (new : ¬ ∃ y, (a,y) ∈ P)
    (k : Presents (sides P a) x) : Coherent (adjoin P (a,x)) := by
  rintro _ ⟨q,m,n,rfl⟩
  by_cases hn : n = 0
  · simpa only [hn,zero_zsmul,zero_add] using h.order q m
  obtain ⟨⟨b,y⟩,hb,rfl⟩ := h.div n hn q m
  obtain ⟨l,r⟩ := step_compare new k hb
  rw [← zsmul_add]
  change 0 ≤ n • (a+b) ↔ 0 ≤ n • (x+y)
  rcases lt_or_gt_of_ne hn with i|i
  · rwa [smul_sign_neg _ i,smul_sign_neg _ i]
  · rwa [smul_sign _ i,smul_sign _ i]

end Dissertation.Phase2.Cuesta.Ehrlich
