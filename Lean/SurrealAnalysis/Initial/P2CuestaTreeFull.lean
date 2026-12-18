import SurrealAnalysis.Initial.P2CuestaTreeCode

/-! Fullness of an abstract lexicographically ordered tree and
surjectivity of its canonical initial representation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Tree
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs
variable {X : Type (u+1)} (T : Signs.Tree X) {x y z : X}

variable [LinearOrder X] (lex : T.Lexicographic)
include lex

theorem immediate_code :
    signTree.Immediate (code T x) (code T y) ↔ T.Immediate x y := by
  change (Prior _ _ ∧ length _ = length _ + 1) ↔ (T.before x y ∧ T.rank y = T.rank x + 1)
  rw [prior_code T lex, code_length,code_length]

theorem chain_code {β : Ordinal.{u}} {f : Set.Iio β → X} :
    signTree.Chain (fun i => code T (f i)) ↔ T.Chain f :=
  ⟨fun h _ _ le => (prior_code T lex).1 (h le),fun h _ _ le => code_prior T lex (h le)⟩

theorem chain_step {β : Ordinal.{u}} {f : Set.Iio β → X} :
    signTree.ChainImmediate (fun i => code T (f i)) (code T y) ↔ T.ChainImmediate f y := by
  change ((∀ i, Prior (code T (f i)) (code T y)) ∧
    length (code T y) = sInf {γ | ∀ i, length (code T (f i)) < γ}) ↔ _
  simp only [prior_code T lex,code_length,Signs.Tree.ChainImmediate]

theorem full_of_onto (onto : Function.Surjective (code T)) : T.Full := by
  constructor
  · intro x
    obtain ⟨u,v,ne,h⟩ := full.1 (code T x)
    obtain ⟨a,rfl⟩ := onto u
    obtain ⟨b,rfl⟩ := onto v
    refine ⟨a,b,fun e => ne (congrArg _ e),?_⟩
    intro y
    rw [← immediate_code T lex,h,(strict T lex).injective.eq_iff,(strict T lex).injective.eq_iff]
  · intro β h f k
    obtain ⟨y,hy⟩ := full.2 _ h _ ((chain_code T lex).2 k)
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,(chain_step T lex).1 hy⟩

variable (h : T.Full)
include h

theorem successors {a : Surreal.{u}} (step : signTree.Immediate (code T x) a) :
    ∃ y, code T y = a := by
  obtain ⟨y,z,ne,r⟩ := h.1 x
  have yi := (immediate_code T lex).2 ((r y).2 (Or.inl rfl))
  have zi := (immediate_code T lex).2 ((r z).2 (Or.inr rfl))
  obtain ⟨u,v,_,c⟩ := full.1 (code T x)
  have n := (strict T lex).injective.ne ne
  rcases (c _).1 yi with e|e <;> rcases (c _).1 zi with g|g
  · exact False.elim (n (e.trans g.symm))
  · exact ((c _).1 step).elim (fun k => ⟨y,e.trans k.symm⟩) (fun k => ⟨z,g.trans k.symm⟩)
  · exact ((c _).1 step).elim (fun k => ⟨z,g.trans k.symm⟩) (fun k => ⟨y,e.trans k.symm⟩)
  · exact False.elim (n (e.trans g.symm))

theorem limits (a : Surreal.{u}) (ha : length a = 0 ∨ Order.IsSuccLimit (length a))
    (earlier : ∀ p, Prior p a → ∃ x, code T x = p) : ∃ x, code T x = a := by
  have pick (i : Set.Iio (length a)) : ∃ x, code T x = restrict a i.val i.property.le :=
    earlier _ (prior_iff_restrict.2 ⟨_,i.property,rfl⟩)
  choose f k using pick
  have pr (i) : Prior (code T (f i)) a := (k i).symm ▸
    (prior_iff_restrict.2 ⟨_,i.property,rfl⟩)
  have len (i) : length (code T (f i)) = i.val := (congrArg length (k i)).trans (length_restrict _ _)
  have c : signTree.Chain (fun i => code T (f i)) := by
    intro i j l
    have e : length (code T (f i)) < length (code T (f j)) := by rw [len,len]; exact l
    exact prior_iff.2 ⟨shorter_of_common (pr i).1 (pr j).1 e.le,e⟩
  obtain ⟨y,hy⟩ := h.2 _ ha f ((chain_code T lex).1 c)
  refine ⟨y,(union_unique c ha ((chain_step T lex).2 hy)).trans (union_unique c ha ?_).symm⟩
  refine ⟨pr,?_⟩
  change length a = sInf {γ | ∀ i, length (code T (f i)) < γ}
  let B := {γ | ∀ i, length (code T (f i)) < γ}
  have b : length a ∈ B := fun i => prior_shorter (pr i)
  apply le_antisymm _ (csInf_le' b)
  by_contra! l
  have d : sInf B ∈ B := csInf_mem ⟨_,b⟩
  have t := d (⟨sInf B,l⟩ : Set.Iio (length a))
  rw [len] at t
  exact lt_irrefl _ t

theorem onto_of_full : Function.Surjective (code T) := by
  suffices k : ∀ α : Ordinal.{u}, ∀ a, length a = α → ∃ x, code T x = a from fun a => k _ a rfl
  intro α
  induction α using Ordinal.limitRecOn with
  | H₁ =>
    intro a e
    exact limits T lex h a (.inl e) (fun _ p => False.elim (Ordinal.not_lt_zero _
      ((prior_shorter p).trans_eq e)))
  | H₂ α ih =>
    intro a e
    have l : α < length a := (Order.lt_succ α).trans_eq e.symm
    obtain ⟨x,d⟩ := ih _ (length_restrict α l.le)
    apply successors T lex h (x := x)
    rw [d]
    exact ⟨prior_iff_restrict.2 ⟨α,l,rfl⟩,
      show length a = length (restrict a α l.le) + 1 from by rwa [length_restrict]⟩
  | H₃ α ha ih =>
    intro a e
    have lim : Order.IsSuccLimit (length a) := e.symm ▸
      (show Order.IsSuccLimit α from ⟨not_isMin_iff_ne_bot.2 ha.1,ha.isSuccPrelimit⟩)
    exact limits T lex h a (.inr lim) (fun p k => ih _ ((prior_shorter k).trans_eq e) p rfl)

omit h in
theorem full_iff_onto : T.Full ↔ Function.Surjective (code T) :=
  ⟨onto_of_full T lex,full_of_onto T lex⟩

end Dissertation.Phase2.Cuesta.Tree
