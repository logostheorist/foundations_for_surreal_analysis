import SurrealAnalysis.Initial.P2CuestaGroupGraph

/-! Ehrlich's recursively defined initial subgroup representation.
At each step, add the simplest separator over the previous image and close
the graph under the group operations and division by nonzero integers. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
variable {A : Type u} [LinearOrderedAddCommGroup A]

variable {P : AddSubgroup (A × Surreal.{u})}

theorem adjoin_old (P : AddSubgroup (A × Surreal.{u})) (a : A) (x : Surreal.{u}) :
    P ≤ hull (adjoin P (a,x)) :=
  fun p h => into_hull _ ⟨p,h,0,by rw [zero_zsmul,zero_add]⟩

theorem adjoin_new (P : AddSubgroup (A × Surreal.{u})) (a : A) (x : Surreal.{u}) :
    (a,x) ∈ hull (adjoin P (a,x)) :=
  into_hull _ ⟨0,P.zero_mem,1,by rw [one_zsmul,add_zero]⟩

theorem image_hull (d : DivisibleGroup A) (a : A) (x : Surreal.{u}) :
    Image (hull (adjoin P (a,x))) = generated (insert x (Image P : Set Surreal)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨b,n,hn,q,m,k,r⟩ := image_mem.1 hz
    apply divisible_mem (generated_divisible _) hn
    have t : q.2 ∈ generated (insert x (Image P : Set Surreal)) :=
      generated_contains (Set.mem_insert_of_mem _ ⟨q,m,rfl⟩)
    have u : x ∈ generated (insert x (Image P : Set Surreal)) :=
      generated_contains (Set.mem_insert _ _)
    have e : k • x + q.2 = n • z := congrArg Prod.snd r
    rw [← e]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ u k) t
  · apply generated_le _ (image_divisible (hull_divisible (pair_divisible d) _))
    rintro _ (rfl|m)
    · exact image_mem.2 ⟨a,adjoin_new _ _ _⟩
    · obtain ⟨b,k⟩ := image_mem.1 m
      exact image_mem.2 ⟨b,adjoin_old P a x k⟩

theorem extend_partial (d : DivisibleGroup A) (h : Partial P) (a : A)
    (new : ¬ ∃ y, (a,y) ∈ P) (k : Presents (sides P a) x) :
    Partial (hull (adjoin P (a,x))) := by
  refine ⟨hull_order (adjoin_order h new k),hull_divisible (pair_divisible d) _,?_⟩
  rw [image_hull d]
  exact ehrlich_c h.init k (fun _ ⟨b,_,m⟩ => image_mem.2 ⟨b,m⟩)
    (fun _ ⟨b,_,m⟩ => image_mem.2 ⟨b,m⟩)

theorem empty_partial (A : Type u) [LinearOrderedAddCommGroup A] :
    Partial (⊥ : AddSubgroup (A × Surreal.{u})) := by
  constructor
  · intro p m
    rw [AddSubgroup.mem_bot.1 m]
    exact iff_of_true le_rfl le_rfl
  · intro n _ x h
    exact ⟨0,AddSubgroup.zero_mem _,by rw [AddSubgroup.mem_bot.1 h,zsmul_zero]⟩
  · intro y h
    obtain ⟨a,m⟩ := image_mem.1 h
    have e : y = 0 := congrArg Prod.snd (AddSubgroup.mem_bot.1 m)
    rw [e]
    exact good_zero _

universe v
theorem union_partial {I : Type v} (f : I → AddSubgroup (A × Surreal.{u}))
    (h : ∀ i, Partial (f i)) (d : Directed (· ≤ ·) f) : Partial (iSup f) := by
  cases isEmpty_or_nonempty I with
  | inl e => rw [iSup_of_empty];exact empty_partial A
  | inr e =>
    have mem := @AddSubgroup.mem_iSup_of_directed _ _ _ e f d
    constructor
    · intro p m
      obtain ⟨i,k⟩ := mem.1 m
      exact (h i).order p k
    · intro n hn p m
      obtain ⟨i,k⟩ := mem.1 m
      obtain ⟨y,l,r⟩ := (h i).div n hn p k
      exact ⟨y,mem.2 ⟨i,l⟩,r⟩
    · intro z m t p
      obtain ⟨a,k⟩ := image_mem.1 m
      obtain ⟨i,l⟩ := mem.1 k
      obtain ⟨b,j⟩ := image_mem.1 ((h i).init z (image_mem.2 ⟨a,l⟩) t p)
      exact image_mem.2 ⟨b,mem.2 ⟨i,j⟩⟩

local infix:50 " ≺ₑ " => WellOrderingRel
private def wf : WellFounded (α := A) WellOrderingRel := IsWellFounded.wf

def seed (P : AddSubgroup (A × Surreal.{u})) (a : A) := Classical.epsilon (Presents (sides P a))

open Classical in
def next (P : AddSubgroup (A × Surreal.{u})) (a : A) :=
  if ∃ y, (a,y) ∈ P then P else hull (adjoin P (a,seed P a))

theorem next_spec (d : DivisibleGroup A) (h : Partial P) (a : A) :
    Partial (next P a) ∧ P ≤ next P a ∧ ∃ y, (a,y) ∈ next P a := by
  unfold next
  split
  next e => exact ⟨h,le_rfl,e⟩
  next e =>
    have m : Presents (sides P a) (seed P a) := Classical.epsilon_spec (presents_step h.order a).exists
    exact ⟨extend_partial d h a e m,adjoin_old _ _ _,_,adjoin_new _ _ _⟩

def stage : A → AddSubgroup (A × Surreal.{u}) :=
  wf.fix (C := fun _ => AddSubgroup (A × Surreal.{u}))
    (fun a f => next (⨆ j : {b // b ≺ₑ a}, f j.val j.property) a)

theorem stage_spec (d : DivisibleGroup A) (a : A) :
    Partial (stage a) ∧ (∀ b, b ≺ₑ a → stage b ≤ stage a) ∧ ∃ y, (a,y) ∈ stage a := by
  induction a using wf.induction with
  | h a ih =>
    let f (j : {b // b ≺ₑ a}) := stage j.val
    have directed : Directed (· ≤ ·) f := by
      intro i j
      rcases trichotomous_of WellOrderingRel i.val j.val with e|e|e
      · exact ⟨j,(ih j j.property).2.1 i e,le_rfl⟩
      · have r : i = j := Subtype.ext e
        exact ⟨j,r ▸ le_rfl,le_rfl⟩
      · exact ⟨i,le_rfl,(ih i i.property).2.1 j e⟩
    have ok := union_partial f (fun j => (ih j j.property).1) directed
    obtain ⟨n,l,y⟩ := next_spec d ok a
    have e : stage a = next (iSup f) a := by unfold stage;rw [WellFounded.fix_eq];rfl
    rw [e]
    exact ⟨n,fun b k => (le_iSup f ⟨b,k⟩).trans l,y⟩

def graph (A : Type u) [LinearOrderedAddCommGroup A] :
    AddSubgroup (A × Surreal.{u}) := ⨆ a : A, stage a

theorem graph_spec (d : DivisibleGroup A) : Partial (graph A) := by
  apply union_partial _ (fun a => (stage_spec d a).1)
  intro a b
  rcases trichotomous_of WellOrderingRel a b with e|rfl|e
  · exact ⟨b,(stage_spec d b).2.1 a e,le_rfl⟩
  · exact ⟨a,le_rfl,le_rfl⟩
  · exact ⟨a,le_rfl,(stage_spec d a).2.1 b e⟩

def embed (a : A) := Classical.epsilon fun y => (a,y) ∈ graph A

theorem embed_graph (d : DivisibleGroup A) (a : A) : (a,embed a) ∈ graph A := by
  obtain ⟨x,h⟩ := (stage_spec d a).2.2
  exact Classical.epsilon_spec (p := fun y => (a,y) ∈ graph A) ⟨x,AddSubgroup.mem_iSup_of_mem (S := stage) a h⟩

theorem embed_range (d : DivisibleGroup A) : Set.range (@embed A _) = (Image (graph A) : Set Surreal) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact image_mem.2 ⟨a,embed_graph d a⟩
  · intro h
    obtain ⟨a,m⟩ := image_mem.1 h
    exact ⟨a,(graph_spec d).order.single (embed_graph d a) m rfl⟩

def embedding (d : DivisibleGroup A) : A →+ Surreal.{u} :=
  AddMonoidHom.mk' embed (fun a b => (graph_spec d).order.single (embed_graph d (a+b))
    ((graph A).add_mem (embed_graph d a) (embed_graph d b)) rfl)

/-- Ehr2001a. An explicit additive order embedding with initial image. -/
theorem ehrlich_a (d : DivisibleGroup A) :
    StrictMono (embedding d) ∧ Initial (Set.range (embedding d)) := by
  refine ⟨fun a b l => ((graph_spec d).order.strict (embed_graph d a) (embed_graph d b)).1 l,?_⟩
  change Initial (Set.range (@embed A _))
  rw [embed_range d]
  exact (graph_spec d).init

end Dissertation.Phase2.Cuesta.Ehrlich
