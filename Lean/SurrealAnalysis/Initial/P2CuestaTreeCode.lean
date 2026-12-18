import SurrealAnalysis.Trees.P2SignFull
import SurrealAnalysis.Pairs.P2SignPairsCompare

/-! Canonical initial representation of a lexicographically ordered tree.
Index sign sequences by the given ordinal order on the predecessors. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Tree
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs
variable {X : Type (u+1)} (T : Signs.Tree X) {x y z : X}

def anc (y : X) (i : Set.Iio (T.rank y)) := ((T.index y).symm i).val

theorem anc_before (y : X) (i : Set.Iio (T.rank y)) : T.before (anc T y i) y :=
  ((T.index y).symm i).property

theorem anc_lt (y : X) {i j : Set.Iio (T.rank y)} (h : i < j) :
    T.before (anc T y i) (anc T y j) := (T.index y).symm.map_rel_iff.2 h

theorem index_lower {a : Ordinal.{u}} (f : Set.Iio a → Ordinal.{u}) (h : StrictMono f)
    (i : Set.Iio a) : i.val ≤ f i := by
  induction i using (InvImage.wf Subtype.val Ordinal.lt_wf).induction with
  | h i ih =>
    by_contra! l
    let j : Set.Iio a := ⟨f i,l.trans i.property⟩
    exact (h (show j < i from l)).not_le (ih j l)

theorem rank_le (h : T.before x y) : T.rank x ≤ (T.index y ⟨x,h⟩).val := by
  let f (i : Set.Iio (T.rank x)) :=
    (T.index y ⟨anc T x i,T.trans (anc_before T x i) h⟩).val
  have m : StrictMono f := fun i j l => (T.index y).map_rel_iff.2 (anc_lt T x l)
  by_contra! l
  let i : Set.Iio (T.rank x) := ⟨_,l⟩
  have lt : f i < (T.index y ⟨x,h⟩).val := (T.index y).map_rel_iff.2 (anc_before T x i)
  exact lt.not_le (index_lower f m i)

theorem rank_lt (h : T.before x y) : T.rank x < T.rank y :=
  (rank_le T h).trans_lt (T.index y ⟨x,h⟩).property

theorem index_eq (h : T.before x y) : (T.index y ⟨x,h⟩).val = T.rank x := by
  induction x using (InvImage.wf T.rank Ordinal.lt_wf).induction with
  | h x ih =>
    apply le_antisymm _ (rank_le T h)
    by_contra! l
    let i : Set.Iio (T.rank y) := ⟨T.rank x,rank_lt T h⟩
    let z := anc T y i
    have k : (T.index y ⟨z,anc_before T y i⟩) = i := (T.index y).apply_symm_apply _
    have j : T.index y ⟨z,anc_before T y i⟩ < T.index y ⟨x,h⟩ := by rw [k]; exact l
    have zx : T.before z x := (T.index y).map_rel_iff.1 j
    have e := ih z (rank_lt T zx) (anc_before T y i)
    rw [k] at e
    exact (rank_lt T zx).ne e.symm

theorem rank_anc (y : X) (i : Set.Iio (T.rank y)) : T.rank (anc T y i) = i.val :=
  (index_eq T (anc_before T y i)).symm.trans
    (congrArg Subtype.val ((T.index y).apply_symm_apply i))

theorem anc_unique (h : T.before x y) (i : Set.Iio (T.rank y)) (e : T.rank x = i.val) :
    anc T y i = x := by
  have k : T.index y ⟨x,h⟩ = i := Subtype.ext ((index_eq T h).trans e)
  rw [← k]
  exact congrArg Subtype.val ((T.index y).symm_apply_apply _)

variable [LinearOrder X]
open Classical in
def address (x : X) : Sequence.{u} :=
  ⟨T.rank x,fun i => decide (anc T x i < x)⟩

def code (x : X) : Surreal.{u} := Signs.realize (address T x)

@[simp] theorem code_length (x : X) : length (code T x) = T.rank x := length_realize _

theorem read (h : T.before x y) : (word (code T y)).plus (T.rank x) = true ↔ x < y := by
  unfold code
  rw [realize_sign _ _ (show T.rank x < (address T y).domain from rank_lt T h)]
  simp only [address,decide_eq_true_eq]
  rw [anc_unique T h _ rfl]

variable (lex : T.Lexicographic)
include lex

theorem follows (p : T.before z x) (h : T.before x y) : z < x ↔ z < y := by
  have k := T.trans p h
  have m := mt (lex x y).2 (fun i => i.2.1 h)
  constructor
  · intro a
    exact lt_of_not_ge fun b => m ⟨z,p,k,.inr ⟨b.lt_of_ne
      (fun e => T.irrefl y (e ▸ k)),a⟩⟩
  · intro a
    exact lt_of_not_ge fun b => m ⟨z,p,k,.inl ⟨b.lt_of_ne
      (fun e => T.irrefl x (e ▸ p)),a⟩⟩

theorem code_prior (h : T.before x y) : Prior (code T x) (code T y) := by
  have l : length (code T x) < length (code T y) := by simpa using rank_lt T h
  refine prior_iff.2 ⟨⟨l.le,?_⟩,l⟩
  intro i hi
  have a : i < T.rank x := by rwa [← code_length]
  let j := (⟨i,a⟩ : Set.Iio (T.rank x))
  have p := anc_before T x j
  have e : T.rank (anc T x j) = i := rank_anc T x j
  rw [← e,Bool.eq_iff_iff,read T p,read T (T.trans p h)]
  exact follows T lex p h

theorem code_lt (h : T.before x y) (k : x < y) : code T x < code T y :=
  compare_at_plus (prior_shorter (code_prior T lex h)) (code_prior T lex h).1.2
    (by rw [code_length]; exact (read T h).2 k)

theorem code_gt (h : T.before x y) (k : y < x) : code T y < code T x :=
  compare_at_minus (prior_shorter (code_prior T lex h)) (code_prior T lex h).1.2
    (by rw [code_length,Bool.eq_false_iff]; exact mt (read T h).1 k.asymm)

theorem strict : StrictMono (code T) := by
  intro x y l
  by_cases h : T.before x y
  · exact code_lt T lex h l
  by_cases k : T.before y x
  · exact code_gt T lex k l
  obtain ⟨z,p,q,⟨a,b⟩|⟨a,b⟩⟩ := (lex x y).1 ⟨l.ne,h,k⟩
  · exact (code_gt T lex p a).trans (code_lt T lex q b)
  · exact False.elim ((l.trans a).asymm b)

theorem initial {p : Surreal.{u}} (h : Prior p (code T y)) :
    ∃ x, T.before x y ∧ code T x = p := by
  have l := prior_shorter h
  rw [code_length] at l
  let i : Set.Iio (T.rank y) := ⟨length p,l⟩
  have k := anc_before T y i
  exact ⟨_,k,prefix_unique (code_prior T lex k).1 h.1
    ((code_length T _).trans (rank_anc T y i))⟩

theorem prior_code : Prior (code T x) (code T y) ↔ T.before x y := by
  refine ⟨?_,code_prior T lex⟩
  intro h
  obtain ⟨a,k,e⟩ := initial T lex h
  exact (strict T lex).injective e ▸ k

end Dissertation.Phase2.Cuesta.Tree
