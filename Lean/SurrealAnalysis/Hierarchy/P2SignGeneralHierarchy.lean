import SurrealAnalysis.Hierarchy.P2SignGeneralMap

/-! Transfinite family from any admissible initial map. The two fixed
sets for a positive level are the images of the original sets under all
finite words in earlier maps, including the empty word. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.General
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.B025 (Extends Separated stage_small small_value ehrlich canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Veblen (Power Common OpenEnds Maps Idx atIndex name decode earlier word word_strict word_fixed
  spread double_lt half_lt scaled_closed)
variable {I : Type u} {G : I → Unary.{u}} {f : Unary.{u}}
variable {x y : Surreal.{u}} {A B : Sides.{u}}

variable {F : Maps.{u}} {a b : Ordinal.{u}}

theorem next_base (s : System B G) : Base (next B G) (seed G B) := by
  refine ⟨seed_small G s.small,fun x => s.pow (next_good s x).2,next_strict s,?_⟩
  intro A x _ p o
  have k := next_uniform s p
  apply cofinal_value k
  · constructor
    · rintro _ ⟨w,z,l,rfl⟩
      rcases l with l|⟨t,q,rfl⟩
      · exact ⟨_,.inl ⟨w,z,l,rfl⟩,le_rfl⟩
      obtain ⟨y,v,d⟩ := o.1 _ q
      have e := (next_good s y).2
      have bound := (s.pow (next_good s t).2).twice (s.pow e) (next_strict s d)
      exact ⟨_,.inr ⟨y,v,rfl⟩,((word_strict s.mono w bound).trans_eq (word_fixed e w)).le⟩
    rintro _ ⟨w,z,r,rfl⟩
    rcases r with r|⟨t,q,rfl⟩
    · exact ⟨_,.inl ⟨w,z,r,rfl⟩,le_rfl⟩
    obtain ⟨y,v,d⟩ := o.2 _ q
    have e := (next_good s y).2
    have bound := (s.pow e).half (s.pow (next_good s t).2) (next_strict s d)
    exact ⟨_,.inr ⟨y,v,rfl⟩,((word_fixed e w).symm.trans_lt (word_strict s.mono w bound)).le⟩
  constructor
  · rintro _ (⟨w,z,l,rfl⟩|⟨t,q,rfl⟩)
    · exact k.1.1 _ ⟨w,z,.inl l,rfl⟩
    exact next_strict s (p.1.1 _ q)
  rintro _ (⟨w,z,l,rfl⟩|⟨t,q,rfl⟩)
  · exact k.1.2 _ ⟨w,z,.inl l,rfl⟩
  exact next_strict s (p.1.2 _ q)

theorem spread_mono (F : Maps.{u}) (h : b < a) (S : Set Surreal.{u}) :
    spread (earlier F b) S ⊆ spread (earlier F a) S := by
  let up : Idx b → Idx a := fun i => name (atIndex i).val ((atIndex i).property.trans h)
  rintro _ ⟨w,z,l,rfl⟩
  refine ⟨w.map up,z,l,?_⟩
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,word,Function.comp_apply,ih,word,Function.comp_apply]
    simp only [up,earlier,decode]

theorem spread_zero (F : Maps.{u}) (S : Set Surreal.{u}) :
    spread (earlier F 0) S = S := by
  ext z
  constructor
  · rintro ⟨w,t,h,rfl⟩
    cases w with
    | nil => exact h
    | cons i w => exact False.elim (not_lt_of_ge (Ordinal.zero_le _) (atIndex i).property)
  exact fun h => ⟨[],z,h,rfl⟩

def stage (B : Sides.{u}) (f : Unary.{u}) (a : Ordinal.{u}) (prev : ∀ b < a, Unary.{u}) :=
  if a = 0 then f else next B (fun i : Idx a => prev (atIndex i).val (atIndex i).property)

def family (B : Sides.{u}) (f : Unary.{u}) : Maps.{u} :=
  WellFounded.fix (C := fun _ => Unary.{u}) wellFounded_lt (stage B f)

theorem family_zero (B : Sides.{u}) (f : Unary.{u}) : family B f 0 = f := by
  rw [family,WellFounded.fix_eq,stage,if_pos rfl]

theorem family_step (h : 0 < a) :
    family B f a = next B (earlier (family B f) a) := by
  conv => lhs; rw [family,WellFounded.fix_eq,stage,if_neg h.ne']
  rfl

structure Level (B : Sides.{u}) (F : Maps.{u}) (a : Ordinal.{u}) : Prop where
  condition : Base (F a) (seed (earlier F a) B)
  bounded : ∀ x, Between B (F a x)
  fixed : ∀ b < a, ∀ x, F b (F a x) = F a x

theorem system_of_levels (sm : SmallSides B) (h : 0 < a) (k : ∀ b < a, Level B F b) :
    System B (earlier F a) := by
  have old (i : Idx a) := k (atIndex i).val (atIndex i).property
  refine ⟨sm,⟨name 0 h⟩,fun i => (old i).bounded,fun i => (old i).condition.strict,
    fun i => (old i).condition.power,?_,fun i => ⟨_,⟨spread_mono F (atIndex i).property _,
      spread_mono F (atIndex i).property _⟩,(old i).condition.regular⟩⟩
  intro i j
  rcases lt_trichotomy (atIndex i).val (atIndex j).val with l|e|g
  · exact .inr (.inl ((old j).fixed _ l))
  · exact .inl ((equivShrink.{u} (Set.Iio a)).symm.injective (Subtype.ext e))
  exact .inr (.inr ((old i).fixed _ g))

variable (p : Base f B)
include p

theorem levels (a : Ordinal.{u}) : Level B (family B f) a := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with e|h
    · subst a
      refine ⟨?_,by rw [family_zero]; exact p.between,
        fun _ h => False.elim (not_lt_of_ge (Ordinal.zero_le _) h)⟩
      rw [seed,spread_zero,spread_zero,family_zero]
      exact p
    have s := system_of_levels p.small h ih
    refine ⟨by rw [family_step h]; exact next_base s,?_,?_⟩
    · rw [family_step h]
      exact fun x => s.bounds (next_good s x).2
    intro b l x
    rw [family_step h]
    have z := (next_good s x).2 (name b l)
    rwa [earlier,decode] at z

theorem positive (h : 0 < a) : System B (earlier (family B f) a) :=
  system_of_levels p.small h (fun b _ => levels p b)

theorem family_rule (h : 0 < a) (q : Presents A x) :
    Presents (cut (earlier (family B f) a) (family B f a) B A) (family B f a x) := by
  rw [family_step h]
  exact next_uniform (positive p h) q

theorem range_family (h : 0 < a) :
    Set.range (family B f a) = ⋂ b, ⋂ (_ : b < a), Function.fixedPoints (family B f b) := by
  ext z
  simp only [Set.mem_iInter,Function.mem_fixedPoints_iff,Set.mem_range]
  constructor
  · rintro ⟨t,rfl⟩ b l
    exact (levels p a).fixed b l t
  intro t
  rw [family_step h]
  exact next_onto (positive p h) (fun i => t _ (atIndex i).property)

theorem hierarchy :
    ∃ F : Maps.{u}, F 0 = f ∧ (∀ a, Base (F a) (seed (earlier F a) B)) ∧
      ∀ a, 0 < a → Set.range (F a) = ⋂ b, ⋂ (_ : b < a), Function.fixedPoints (F b) :=
  ⟨family B f,family_zero B f,fun a => (levels p a).condition,fun _ h => range_family p h⟩

end Dissertation.Phase2.Signs.General
