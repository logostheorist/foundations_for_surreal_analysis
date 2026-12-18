import SurrealAnalysis.Ancestors.P2SignGeneration
import SurrealAnalysis.Ancestors.P2CompoundClosure

/-! Construction stages give precisely the individually generated operations.
Chosen least-stage witnesses control a typed language of actual finite terms,
including parameters, arbitrary finite substitutions and nullary symbols. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Generation
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Ordinal
variable {n : ℕ} {a : Ordinal.{u}} {f : Op.{u} n}

private theorem compose_sound {S : Stock.{u}}
    (h : ∀ k g, S k g → Compounds.Syntax.Generated g)
    (p : Compose S n f) : Compounds.Syntax.Generated f := by
  induction p with
  | base t => exact h _ _ t
  | subst _ _ l r => exact .comp l r

private theorem ring_sound {S : Stock.{u}}
    (h : ∀ k g, S k g → Compounds.Syntax.Generated g)
    (p : RingHull S n f) : Compounds.Syntax.Generated f := by
  induction p with
  | base t => exact h _ _ t
  | const c => exact .literal c
  | coord i => exact .coord i
  | add _ _ l r => exact l.add r
  | sub _ _ l r => exact l.sub r
  | mul _ _ l r => exact l.mul r

theorem stage_sound (h : stage a n f) : Compounds.Syntax.Generated f := by
  induction a using Ordinal.induction generalizing n with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with e|p
    · subst a
      exact ring_sound (fun _ _ t => False.elim t) ((at_zero _ _).mp h)
    have old : ∀ k g, previous stage a k g → Compounds.Syntax.Generated g := by
      rintro _ _ ⟨b,t,u⟩
      exact ih _ t u
    have new : ∀ k g, fresh a k g → Compounds.Syntax.Generated g := by
      rintro _ _ ⟨I,ar,G,q,T,t⟩
      exact .adj T (fun i => old _ _ (q i)) t
    exact compose_sound (fun k g t => t.elim (old k g) (compose_sound new))
      ((hierarchy.positive p).mp h)

theorem stages_iff : ExistsAt f ↔ Compounds.Syntax.Generated f :=
  ⟨fun ⟨_,h⟩ => stage_sound h,generated_stage⟩

/-- A set of term codes at every arity. The values of the named symbols
and parameters do not occur as part of the code. -/
inductive Term (D : Naming.{u}) (P : Type u) (n : ℕ) : Type u
  | coord (i : Fin n)
  | zero
  | one
  | param (p : P)
  | app (i : D.index) (args : Fin (D.arity i) → Term D P n)
  | add (s t : Term D P n)
  | sub (s t : Term D P n)
  | mul (s t : Term D P n)

variable {P : Type u} {D : Naming.{u}} (params : P → Surreal.{u})

def Term.value : Term D P n → Op.{u} n
  | .coord i => fun x => x i
  | .zero => fun _ => 0
  | .one => fun _ => 1
  | .param p => fun _ => params p
  | .app i v => fun x => D.interp i (fun j => (v j).value x)
  | .add s t => fun x => s.value x + t.value x
  | .sub s t => fun x => s.value x - t.value x
  | .mul s t => fun x => s.value x * t.value x

theorem Term.stage (h : ∀ i, Generation.stage a _ (D.interp i))
    (t : Term D P n) : Generation.stage a n (t.value params) := by
  induction t with
  | coord i => exact hierarchy.poly (.coord i)
  | zero => exact hierarchy.poly (.const 0)
  | one => exact hierarchy.poly (.const 1)
  | param p => exact hierarchy.poly (.const _)
  | app i args ih => exact hierarchy.subst (g := D.interp i) (v := fun j => (args j).value params) (h i) ih
  | add _ _ l r => exact (arithmetic l r).1
  | sub _ _ l r => exact (arithmetic l r).2.1
  | mul _ _ l r => exact (arithmetic l r).2.2

def Term.symbol (D : Naming.{u}) (P : Type u) (i : D.index) : Term D P (D.arity i) :=
  .app i (fun j => .coord j)

theorem Term.symbol_value (i : D.index) :
    (Term.symbol D P i).value params = D.interp i := rfl

def termGenerations (D : Naming.{u}) :=
  {a : Ordinal.{u} | ∃ n, ∃ t : Term D P n, least (t.value params) = a}

variable {I : Type u} {ar : I → ℕ}

theorem generation_sup (G : ∀ i, Op.{u} (ar i)) (p : ∀ i, ExistsAt (G i)) :
    ∃ (w : ∀ i, Presentation (G i)) (D : Naming.{u}),
      (∀ i, hierarchy.trace (least (G i)) (w i)) ∧
      Set.range D.name = ancestors edge (Set.range fun i => node (w i)) ∧
      (∀ n (t : Term D P n), stage (⨆ i, least (G i)) n (t.value params)) ∧
      IsLUB (termGenerations params D) (⨆ i, least (G i)) := by
  obtain ⟨w,t,_⟩ := hierarchy.choose_roots G p
  let R := Set.range (fun i => node (w i))
  obtain ⟨D,e⟩ := naming_exists R
  let m := ⨆ i, least (G i)
  have bound : ∀ j ∈ ancestors edge R, stage m j.arity j.op := by
    let U := {j | ∃ i, j ∈ ancestors edge {node (w i)}}
    have r : R ⊆ U := by
      rintro _ ⟨i,rfl⟩
      exact ⟨i,root_mem edge _ rfl⟩
    have c : ∀ j ∈ U, ∀ k, edge k j → k ∈ U := by
      rintro _ ⟨i,hi⟩ k h
      exact ⟨i,child_mem edge _ hi h⟩
    intro j hj
    obtain ⟨i,l⟩ := ancestors_least edge R U r c hj
    exact hierarchy.mono (Ordinal.le_iSup (fun i => least (G i)) i) (t i _ l)
  have valid : ∀ i, stage m _ (D.interp i) := by
    intro i
    apply bound (D.name i)
    rw [← e]
    exact Set.mem_range_self _
  refine ⟨w,D,t,e,fun _ v => v.stage params valid,?_,?_⟩
  · rintro _ ⟨k,v,rfl⟩
    have h := v.stage params valid
    exact (stage_iff ⟨_,h⟩).mp h
  intro a upper
  refine Ordinal.iSup_le fun i => upper ?_
  have h : node (w i) ∈ Set.range D.name := by
    rw [e]
    exact root_mem edge _ (Set.mem_range_self i)
  obtain ⟨j,eq⟩ := h
  refine ⟨_,Term.symbol D P j,?_⟩
  exact congrArg (fun q : Node.{u} => least q.op) eq

end Dissertation.Phase2.Signs.Generation
