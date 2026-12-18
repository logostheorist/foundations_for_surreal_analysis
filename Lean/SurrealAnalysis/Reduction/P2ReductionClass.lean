import SurrealAnalysis.Reduction.P2ReductionOrder
import SurrealAnalysis.Runs.P2SignConcat

/-! Theorems 29 and 30. The quotient is large, each fiber is small,
and the repeated plus-minus tail gives a large chain in one initial run. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal)
open Dissertation.ChainReview
local notation "ι" => Ordinal.toSurreal
variable {x y z : Surreal.{u}} {p q r : Pair.{u}}
open Signs B045
open B025 (Extends)

abbrev Fibre (q : Admissible.{u}) := {p : Admissible.{u} // E.r p q}

theorem fibre_small (q : Admissible.{u}) : Small.{u} (Fibre q) := by
  letI : Small.{u} ℝ := small_lift.{0,u,0} ℝ
  apply small_of_injective.{u} (f := fun p : Fibre q => p.val.val.2)
  intro p r h
  have a : p.val.val.1 = q.val.1 := p.property
  have b : r.val.val.1 = q.val.1 := r.property
  exact Subtype.ext (Subtype.ext (Prod.ext (a.trans b.symm) h))

theorem no_fibre_equiv (q : Admissible.{u}) : ¬ Nonempty (Fibre q ≃ Surreal.{u}) := by
  rintro ⟨e⟩
  letI := fibre_small q
  exact not_small_ordinal.{u,u} (small_of_injective (e.symm.injective.comp toSurreal.injective))

/-- Append i consecutive copies of the pair (+,-), including at limits. -/
def repeatPair (x : Surreal.{u}) (i : Ordinal.{u}) :=
  realize ⟨length x + 2*i,fun j => if j.val < length x then (word x).plus j.val
    else decide ((j.val - length x) % 2 = 0)⟩

theorem repeat_length (x : Surreal.{u}) (i : Ordinal.{u}) :
    length (repeatPair x i) = length x + 2*i := length_realize _

theorem repeat_sign (x : Surreal.{u}) (i j : Ordinal.{u}) (l : j < length x + 2*i) :
    (word (repeatPair x i)).plus j = if j < length x then (word x).plus j
    else decide ((j - length x) % 2 = 0) :=
  realize_sign ⟨length x + 2*i,fun t => if t.val < length x then (word x).plus t.val
    else decide ((t.val - length x) % 2 = 0)⟩ j l

theorem repeat_prefix (x : Surreal.{u}) (i : Ordinal.{u}) : Extends x (repeatPair x i) := by
  have h := Ordinal.le_add_right (length x) (2*i)
  exact ⟨h.trans_eq (repeat_length _ _).symm, fun j hj => by
    rw [repeat_sign _ _ _ (hj.trans_le h),if_pos (show j < length x from hj)]⟩

theorem repeat_mono (x : Surreal.{u}) : StrictMono (repeatPair x) := by
  intro i j h
  have t := add_lt_add_left (mul_lt_mul_of_pos_left h (show (0:Ordinal.{u}) < 2 by norm_num)) (length x)
  apply Address.compare.mp
  refine ⟨length x+2*i,?_,?_⟩
  · intro k l
    have a : k < (word (repeatPair x i)).len := l.trans_eq (repeat_length _ _).symm
    have b : k < (word (repeatPair x j)).len := (l.trans t).trans_eq (repeat_length _ _).symm
    rw [Word.sym,Word.sym,if_pos a,if_pos b,repeat_sign x i k l,repeat_sign x j k (l.trans t)]
  have b : length x+2*i < (word (repeatPair x j)).len := t.trans_eq (repeat_length _ _).symm
  rw [Word.end_at (show (word (repeatPair x i)).len = _ from repeat_length x i),
    Word.sym,if_pos b,repeat_sign x j _ t,if_neg (not_lt.mpr (Ordinal.le_add_right _ _)),
    Ordinal.add_sub_cancel,Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
  simp

theorem repeat_shared (h : ¬∃ a, x = ι a) (i j : Ordinal.{u}) :
    SharedMinus (repeatPair x i) (repeatPair x j) := by
  have g := first_minus x ((major x).lt_of_ne (fun e => h ⟨_,e⟩))
  have t : B049.alpha x < length x := by
    by_contra! n
    rw [Word.sym,if_neg (not_lt.mpr (show (word x).len ≤ _ from n))] at g
    cases g
  have read (k l : Ordinal.{u}) (hl : l < length x) :
      (word (repeatPair x k)).sym l = (word x).sym l := by
    have a := repeat_prefix x k
    rw [Word.sym,Word.sym,if_pos (show l < (word x).len from hl),if_pos (show l < (word (repeatPair x k)).len from hl.trans_le a.1),a.2 _ hl]
  exact ⟨_,(read i _ t).trans g,(read j _ t).trans g,fun k l =>
    (read i _ (l.trans t)).trans (read j _ (l.trans t)).symm⟩

def family (p : Pair.{u}) (i : Ordinal.{u}) : Pair.{u} := (repeatPair p.1 i,p.2)

theorem large_chain (h : ¬∃ a, p.1 = ι a) (r : p.2 ≠ 0) :
    Chain (Set.range (family p)) ∧ ¬Small.{u} (Set.range (family p)) := by
  have step {i j} (l : i < j) : Red (family p i) (family p j) :=
    ⟨repeat_mono _ l,.inl (repeat_shared h i j)⟩
  constructor
  · constructor
    · rintro _ ⟨i,rfl⟩
      refine ⟨r,fun a e => ?_⟩
      obtain ⟨k,m,_⟩ := repeat_shared h i i
      have t := (minus_limit _ m).2
      change repeatPair p.1 i = ι a at e
      rw [e,fixed] at t
      exact (lt_irrefl _ t).elim
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy i j with l|l|l
    · exact .inr (.inl (step l))
    · exact .inl (congrArg _ l)
    exact .inr (.inr (step l))
  intro sm
  apply not_small_ordinal.{u,u}
  apply small_of_injective (f := fun i => (⟨family p i,i,rfl⟩ : Set.range (family p)))
  exact fun i j e => (repeat_mono p.1).injective (congrArg (fun a => a.val.1) e)

theorem proper_first_chain :
    ∃ C : Set Pair.{u}, Chain C ∧ ¬Small.{u} C ∧
      ∀ p ∈ C, ∀ q ∈ C, SharedMinus p.1 q.1 := by
  let p : Pair.{u} := (-1,1)
  have h : ¬ ∃ a, p.1 = ι a := by
    rintro ⟨a,h⟩
    have t := (toSurreal.monotone (Ordinal.zero_le a))
    rw [← h,emb_zero] at t
    exact (neg_lt_zero.mpr zero_lt_one).not_le t
  obtain ⟨l,u⟩ := large_chain h one_ne_zero
  refine ⟨_,l,u,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact repeat_shared h i j

end Dissertation.Phase2.Reduction
