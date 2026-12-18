import SurrealAnalysis.Runs.P2SignOmegaGrouped

/-! Constant-sign extensions and unions of proper prefixes. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Stretch
open Ordinal Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero phi phi_normal phi_fixed)
open Dissertation.SurdReview (Prior prior_shorter)
open Omega
variable {x y z : Surreal.{u}} {i j t a : Ordinal.{u}} {s : Bool}

abbrev count (x : Surreal.{u}) := countBefore x (length x)

structure UnionAt (v : Set.Iio t → Surreal.{u}) (x : Surreal.{u}) : Prop where
  prior : ∀ k, Prior (v k) x
  cofinal : ∀ j < length x, ∃ k, j < length (v k)

def Continuous (f : Surreal.{u} → Surreal.{u}) :=
  ∀ {t : Ordinal.{u}} {v : Set.Iio t → Surreal.{u}} {x},
    IsLimit t → UnionAt v x → UnionAt (fun k => f (v k)) (f x)

structure Run (x y : Surreal.{u}) (s : Bool) (t : Ordinal.{u}) : Prop where
  pre : Extends x y
  size : length y = length x + t
  read : ∀ k, length x ≤ k → k < length y → (word y).plus k = s

theorem run_exists (x : Surreal.{u}) (s : Bool) (t : Ordinal.{u}) : ∃ y, Run x y s t := by
  let w : Sequence := ⟨length x + t, fun k => if k.val < length x then (word x).plus k.val else s⟩
  have e : length (realize w) = length x + t := length_realize _
  have l := (Ordinal.le_add_right (length x) t).trans_eq e.symm
  refine ⟨realize w,⟨l,?_⟩,e,?_⟩
  · intro k h
    rw [realize_sign w k ((h.trans_le l).trans_eq e)]
    exact (if_pos (show k < length x from h)).symm
  intro k h g
  rw [realize_sign w k (g.trans_eq e)]
  exact if_neg h.not_lt

theorem single (x : Surreal.{u}) (s : Bool) : Run x (child x s) s 1 := by
  refine ⟨(child_immediate x s).1.1,by rw [length_child,Ordinal.add_one_eq_succ],?_⟩
  intro k h g
  rw [length_child] at g
  rw [h.antisymm (le_of_lt_succ g) |>.symm,last_sign]

theorem Run.shorten (r : Run x z s t) (p : Extends x y) (q : Extends y z) :
    Run x y s (length y - length x) :=
  ⟨p,(Ordinal.add_sub_cancel_of_le p.1).symm,
    fun k h g => (q.2 k g).trans (r.read k h (g.trans_le q.1))⟩

theorem Run.join (p : Run x y s i) (q : Run y z s j) : Run x z s (i+j) := by
  refine ⟨extends_trans p.pre q.pre,by rw [q.size,p.size,add_assoc],?_⟩
  intro k h g
  rcases lt_or_ge k (length y) with l|l
  · exact (q.pre.2 k l).symm.trans (p.read k h l)
  exact q.read k l g

theorem count_limit (x : Surreal.{u}) (l : IsLimit t) (_h : t ≤ length x) :
    countBefore x t = ⨆ k : Set.Iio t, countBefore x k.val := by
  apply le_antisymm
  · apply le_of_not_gt
    intro g
    have b := ((word x).rank_iff _ _ _).mp g
    exact ((word x).rank_iff (positiveSign x) _ _ |>.mpr (lt_succ _)).not_le
      (Ordinal.le_iSup (fun k : Set.Iio t => countBefore x k.val) ⟨_,l.succ_lt b⟩)
  exact Ordinal.iSup_le fun k => (word x).rank_mono _ k.property.le

theorem count_pre (p : Extends x y) (h : i ≤ length x) :
    countBefore x i = countBefore y i := by
  classical
  induction i using Ordinal.limitRecOn with
  | H₁ => simp [countBefore]
  | H₂ i ih =>
    have b := succ_le_iff.mp h
    have e := ih b.le
    unfold countBefore at *
    rw [Dissertation.B045.Word.rank_next b,Dissertation.B045.Word.rank_next (b.trans_le p.1),e]
    unfold positiveSign; rw [p.2 i b]
  | H₃ i l ih =>
    rw [count_limit x l h,count_limit y l (h.trans p.1)]
    exact iSup_congr fun k => ih k k.property (k.property.le.trans h)

theorem Run.count_eq (r : Run x y s t) :
    count y = count x + if s then t else 0 := by
  unfold count
  rw [count_pre r.pre le_rfl]
  cases s
  · rw [if_neg (by decide : false ≠ true),add_zero]
    exact (Dissertation.B045.Word.rank_same r.pre.1 le_rfl fun k h g =>
      by simp [positiveSign,r.read k h g]).symm
  rw [if_pos rfl,r.size]
  exact rank_run r.size.ge fun k h g => r.read k h (g.trans_eq r.size.symm)

theorem UnionAt.count_eq {v : Set.Iio t → Surreal.{u}} (u : UnionAt v x) :
    count x = ⨆ k, count (v k) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro g
    obtain ⟨k,h⟩ := u.cofinal _ (((word x).rank_iff _ _ _).mp g)
    have l := ((word x).rank_iff (positiveSign x) _ _).mpr h
    change _ < countBefore x _ at l
    rw [← count_pre (u.prior k).1 le_rfl] at l
    exact l.not_le (Ordinal.le_iSup (fun k => count (v k)) k)
  refine Ordinal.iSup_le fun k => ?_
  unfold count
  rw [count_pre (u.prior k).1 le_rfl]
  exact (word x).rank_mono _ (u.prior k).1.1


theorem unionPrefix (x : Surreal.{u}) (l : IsLimit t) (e : length x = t) :
    UnionAt (fun k : Set.Iio t => restrict x k.val (k.property.le.trans_eq e.symm)) x := by
  constructor
  · intro k
    exact prior_iff_restrict.mpr ⟨_,k.property.trans_eq e.symm,rfl⟩
  intro j h
  refine ⟨⟨_,l.succ_lt (h.trans_eq e)⟩,?_⟩
  rw [length_restrict]
  exact lt_succ _

theorem UnionAt.unique {v : Set.Iio t → Surreal.{u}} (h : UnionAt v x) (g : UnionAt v y) :
    x = y := by
  suffices ∀ u w, UnionAt v u → UnionAt v w → Extends u w from
    extends_antisymm (this _ _ h g) (this _ _ g h)
  intro u w p q
  constructor
  · by_contra! z
    obtain ⟨k,hk⟩ := p.cofinal _ z
    exact hk.not_le (q.prior k).1.1
  intro i l
  obtain ⟨k,hk⟩ := p.cofinal _ l
  exact ((p.prior k).1.2 i hk).symm.trans ((q.prior k).1.2 i hk)

theorem UnionAt.size {v : Set.Iio t → Surreal.{u}} (h : UnionAt v x) :
    length x = ⨆ k, length (v k) := by
  refine le_antisymm (le_of_not_gt fun g => ?_) (Ordinal.iSup_le fun k => (h.prior k).1.1)
  obtain ⟨k,hk⟩ := h.cofinal _ g
  exact hk.not_le (Ordinal.le_iSup (fun k => length (v k)) k)

theorem run_zero (x : Surreal.{u}) (s : Bool) : Run x x s 0 :=
  ⟨extends_refl _, by simp, fun _ h g => (g.not_le h).elim⟩

theorem Run.take (r : Run x y s t) (h : i ≤ t) :
    ∃ z, Run x z s i ∧ Extends z y := by
  have l := (add_le_add_left h (length x)).trans_eq r.size.symm
  have p := restrict_prefix _ l
  have e := length_restrict _ l
  exact ⟨_,⟨shorter_of_common r.pre p ((Ordinal.le_add_right _ _).trans_eq e.symm),e,
    fun k a b => (p.2 k b).trans (r.read k a (b.trans_le p.1))⟩,p⟩

theorem Run.last (p : Run x y s (succ t)) (q : Run x z s t) (l : Extends z y) :
    y = child z s := by
  have e : length y = succ (length z) := by rw [p.size,q.size,Ordinal.add_succ]
  have b := (lt_succ _).trans_eq e.symm
  have a := p.read _ q.pre.1 b
  exact (recover_child (show signTree.Immediate z y from ⟨prior_iff.mpr ⟨l,b⟩,e⟩)).trans
    (congrArg _ a)

end Dissertation.Phase2.Signs.Stretch
