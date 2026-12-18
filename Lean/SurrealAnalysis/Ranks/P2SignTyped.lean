import SurrealAnalysis.Ranks.P2SignFamilies
import SurrealAnalysis.Ancestors.P2SignAncestors

/-! Typed unary terms use exactly the arithmetic and composition
interpretations when every symbol is unary or nullary. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

open Dissertation.SurdReview.Genetic
open Generation

variable {P : Type u} (D : Naming.{u}) (params : P → Surreal.{u})

def actual : D.index ⊕ P → Unary.{u}
  | .inl i => fun x => D.interp i (fun _ => x)
  | .inr p => fun _ => params p

def asUnary (t : Term D P 1) (x : Surreal.{u}) : Surreal.{u} :=
  t.value params (fun _ => x)

theorem substitute (c : Code (D.index ⊕ P)) (v : Term D P 1) :
    ∃ t : Term D P 1, asUnary D params t = value (actual D params) c ∘ asUnary D params v := by
  induction c generalizing v with
  | var => exact ⟨v,rfl⟩
  | zero => exact ⟨.zero,rfl⟩
  | one => exact ⟨.one,rfl⟩
  | gen i =>
    cases i with
    | inl k => exact ⟨.app k (fun _ => v),rfl⟩
    | inr p => exact ⟨.param p,rfl⟩
  | add _ _ l r =>
    obtain ⟨s,hs⟩ := l v
    obtain ⟨t,ht⟩ := r v
    exact ⟨.add s t,congrArg₂ (· + ·) hs ht⟩
  | sub _ _ l r =>
    obtain ⟨s,hs⟩ := l v
    obtain ⟨t,ht⟩ := r v
    exact ⟨.sub s t,congrArg₂ (· - ·) hs ht⟩
  | mul _ _ l r =>
    obtain ⟨s,hs⟩ := l v
    obtain ⟨t,ht⟩ := r v
    exact ⟨.mul s t,congrArg₂ (· * ·) hs ht⟩
  | comp s t l r =>
    obtain ⟨w,hw⟩ := r v
    obtain ⟨z,hz⟩ := l w
    rw [hw] at hz
    exact ⟨z,hz⟩

variable (arity : ∀ i, D.arity i ≤ 1)
include arity

theorem expand (t : Term D P 1) :
    ∃ c, asUnary D params t = value (actual D params) c := by
  induction t with
  | coord _ => exact ⟨.var,rfl⟩
  | zero => exact ⟨.zero,rfl⟩
  | one => exact ⟨.one,rfl⟩
  | param p => exact ⟨.gen (.inr p),rfl⟩
  | app i v ih =>
    by_cases h : 0 < D.arity i
    · let k : Fin (D.arity i) := ⟨0,h⟩
      obtain ⟨s,hs⟩ := ih k
      refine ⟨.comp (.gen (.inl i)) s,?_⟩
      funext x
      apply congrArg (D.interp i)
      funext j
      have e : j = k := Fin.ext (Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (j.isLt.trans_le (arity i))))
      subst j
      exact congrFun hs x
    · refine ⟨.gen (.inl i),?_⟩
      funext x
      apply congrArg (D.interp i)
      funext j
      exact False.elim (h (Nat.zero_le _ |>.trans_lt j.isLt))
  | add _ _ l r =>
    obtain ⟨s,hs⟩ := l
    obtain ⟨t,ht⟩ := r
    exact ⟨.add s t,congrArg₂ (· + ·) hs ht⟩
  | sub _ _ l r =>
    obtain ⟨s,hs⟩ := l
    obtain ⟨t,ht⟩ := r
    exact ⟨.sub s t,congrArg₂ (· - ·) hs ht⟩
  | mul _ _ l r =>
    obtain ⟨s,hs⟩ := l
    obtain ⟨t,ht⟩ := r
    exact ⟨.mul s t,congrArg₂ (· * ·) hs ht⟩

theorem typed_rank (r : Unary.{u} → Rank.{u}) :
    (⨆ t, r (asUnary D params t)) = closureRank (actual D params) r := by
  apply le_antisymm
  · apply iSup_le
    intro t
    obtain ⟨c,e⟩ := expand D params arity t
    rw [e]
    exact le_iSup (fun c => r (value (actual D params) c)) c
  apply iSup_le
  intro c
  obtain ⟨t,e⟩ := substitute D params c (.coord 0)
  have l := le_iSup (fun t => r (asUnary D params t)) t
  rw [e] at l
  exact l

omit arity in
theorem narrow_indicator :
    let a : Surreal.{u} := toSurreal (eps 0)
    let f : Unary.{u} := fun x => (if a ≤ x then 1 else 0) * (if x ≤ a then 1 else 0)
    BVR f = 0 ∧ VR f = 0 ∧ BVR (fun _ => a) = 1 ∧ VR (fun _ => a) = 1 := by
  intro a f
  have h : BVR f ≤ 0 := by
    rw [← WithTop.coe_zero,uniform_iff]
    intro d x _
    have h0 : length (0 : Surreal.{u}) < phi (0+1) d := by
      rw [length_zero]
      exact phi_pos (Ordinal.succ_pos _) d
    have h1 : length (1 : Surreal.{u}) < phi (0+1) d := by
      rw [← emb_unit,length_ordinal]
      exact one_lt_phi (Ordinal.succ_pos _) d
    dsimp [f]
    split <;> split <;> simp only [zero_mul,mul_zero,one_mul] <;> assumption
  exact ⟨le_antisymm h bot_le,le_antisymm ((bridge _).1.trans h) bot_le,epsilon_case⟩

end Dissertation.Phase2.Signs.Ranks
