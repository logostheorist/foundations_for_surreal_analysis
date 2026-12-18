import SurrealAnalysis.Hierarchy.P2SignConstruct

/-! A joint surreal-valued hierarchy obtained by recursion on the index.
The omega map is the initial level. No global fixed-point or ordinal
agreement theorem is used as a premise. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

def name {a : Ordinal.{u}} (b : Ordinal.{u}) (h : b < a) : Idx a :=
  equivShrink.{u} (Set.Iio a) ⟨b,h⟩

theorem decode {a b : Ordinal.{u}} (h : b < a) : (atIndex (name b h)).val = b := by
  simp [name,atIndex]

variable {F : Maps.{u}} {a b : Ordinal.{u}}

theorem seeds_mono (F : Maps.{u}) (h : b < a) :
    spread (earlier F b) {0} ⊆ spread (earlier F a) {0} := by
  let up : Idx b → Idx a := fun i => name (atIndex i).val ((atIndex i).property.trans h)
  rintro _ ⟨w,_,rfl,rfl⟩
  refine ⟨w.map up,0,rfl,?_⟩
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,word,Function.comp_apply,ih,word,Function.comp_apply]
    simp only [up,earlier,decode]

def stageMap (a : Ordinal.{u}) (prev : ∀ b < a, Unary.{u}) : Unary.{u} :=
  if a = 0 then omegaMap else nextMap (fun i : Idx a => prev (atIndex i).val (atIndex i).property)

def Phi : Maps.{u} := WellFounded.fix (C := fun _ => Unary.{u}) wellFounded_lt stageMap

theorem phi_base : Phi.{u} 0 = omegaMap := by rw [Phi,WellFounded.fix_eq,stageMap,if_pos rfl]

theorem phi_step (h : 0 < a) : Phi a = nextMap (earlier Phi a) := by
  conv => lhs; rw [Phi,WellFounded.fix_eq,stageMap,if_neg h.ne']
  rfl

structure Level (F : Maps.{u}) (a : Ordinal.{u}) : Prop where
  strict : StrictMono (F a)
  power : ∀ x, Power (F a x)
  fixed : ∀ b < a, ∀ x, F b (F a x) = F a x
  regular : Regular (F a) (spread (earlier F a) {0})

theorem system_of_levels (base : F 0 = omegaMap) (h : 0 < a) (k : ∀ b < a, Level F b) :
    System (earlier F a) := by
  have old (i : Idx a) := k (atIndex i).val (atIndex i).property
  refine ⟨⟨name 0 h,by rw [earlier,decode,base]⟩,fun i => (old i).strict,
    fun i => (old i).power,?_,fun i => ⟨_,seeds_mono F (atIndex i).property,(old i).regular⟩⟩
  intro i j
  rcases lt_trichotomy (atIndex i).val (atIndex j).val with l|e|g
  · exact .inr (.inl ((old j).fixed _ l))
  · exact .inl ((equivShrink.{u} (Set.Iio a)).symm.injective (Subtype.ext e))
  exact .inr (.inr ((old i).fixed _ g))

theorem levels (a : Ordinal.{u}) : Level Phi a := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with e|h
    · subst a
      have seeds : spread (earlier Phi.{u} 0) {0} = {0} := by
        ext y
        constructor
        · rintro ⟨w,_,rfl,rfl⟩
          cases w with
          | nil => rfl
          | cons i w => exact False.elim (not_lt_of_ge (Ordinal.zero_le _) (atIndex i).property)
        rintro rfl
        exact ⟨[],0,rfl,rfl⟩
      refine ⟨by rw [phi_base]; exact om_strict,?_,fun _ h => False.elim (not_lt_of_ge (Ordinal.zero_le _) h),?_⟩
      · rw [phi_base]
        exact fun x => ⟨x,rfl⟩
      rw [seeds,phi_base]
      exact omega_regular
    have s := system_of_levels phi_base h ih
    refine ⟨by rw [phi_step h]; exact next_strict s,?_,?_,by rw [phi_step h]; exact next_regular s⟩
    · rw [phi_step h]
      exact fun x => s.pow (next_good s x).2
    intro b l x
    rw [phi_step h]
    have z := (next_good s x).2 (name b l)
    rwa [earlier,decode] at z

theorem canonical_hierarchy : Canonical Phi.{u} := by
  refine ⟨phi_base,fun a => (levels a).strict,fun a => (levels a).fixed,?_⟩
  intro a h x
  rw [phi_step h]
  exact (next_good (system_of_levels phi_base h (fun b _ => levels b)) x).1

theorem application (a : Ordinal.{u}) :
    BirthdayBound a (Phi a) ∧ Agrees a (Phi a) ∧
    Compounds.Syntax.Generated (liftOne (Phi a)) ∧
    Generation.least (liftOne (Phi a)) ≤ day a ∧
    VR (Phi a) = ↑a ∧ PVR (Phi a) 0 = ↑a ∧ BVR (Phi a) = ↑a ∧ PBVR (Phi a) 0 = ↑a ∧
    ∀ d, PVR (Phi a) d ≤ ↑a ∧ PBVR (Phi a) d ≤ ↑a := by
  have k := canonical_hierarchy.{u}
  obtain ⟨g,e⟩ := k.generation a
  obtain ⟨⟨v,p,l⟩,b,q,r⟩ := k.ranks a
  exact ⟨k.bound a,k.agrees a,g,e,v,p,b,q,fun d => ⟨l d,r d⟩⟩

end Dissertation.Phase2.Signs.Veblen
