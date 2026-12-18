import SurrealAnalysis.Runs.P2SignStretchFixed
/-! Transport the actual pair boundaries. The first pair starts at zero,
whereas every later pair starts at the image of the input prefix. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Stretch
open Ordinal _root_.Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero phi phi_normal phi_fixed)
open Dissertation.SurdReview (Prior prior_shorter)
open Omega
variable {x y z : Surreal.{u}} {i j t a : Ordinal.{u}} {s : Bool}

open Pairs Veblen
local notation "pairs" => Dissertation.B045.phi

def before (x : Surreal.{u}) (i : Ordinal.{u}) :=
  restrict x (start (word x) i) (start_le _ _)
def mid (x : Surreal.{u}) (i : Ordinal.{u}) :=
  restrict x (middle (word x) i) ((mid_le_end _ _).trans (start_le _ _))
def left (a : Ordinal.{u}) (x : Surreal.{u}) (i : Ordinal.{u}) :=
  if i = 0 ∨ alpha x i ≠ 0 then phi a (gamma x i) else 0
def right (a : Ordinal.{u}) (x : Surreal.{u}) (i : Ordinal.{u}) :=
  minus a (gamma x i) * beta x i
def boundary (a : Ordinal.{u}) (x : Surreal.{u}) (i : Ordinal.{u}) :=
  if i = 0 then 0 else Phi a (before x i)

theorem len_before (x : Surreal.{u}) (i : Ordinal.{u}) :
    length (before x i) = start (word x) i := length_restrict _ _
theorem len_mid (x : Surreal.{u}) (i : Ordinal.{u}) :
    length (mid x i) = middle (word x) i := length_restrict _ _
theorem pre_before (x : Surreal.{u}) (i : Ordinal.{u}) :
    Extends (before x i) x := restrict_prefix _ _
theorem pre_mid (x : Surreal.{u}) (i : Ordinal.{u}) :
    Extends (mid x i) x := restrict_prefix _ _

theorem first_part (x : Surreal.{u}) (i : Ordinal.{u}) :
    Run (before x i) (mid x i) true (alpha x i) := by
  refine ⟨shorter_of_common (pre_before _ _) (pre_mid _ _) (by
    rw [len_before,len_mid]; exact begin_le_mid _ _),by rw [len_before,len_mid,middle_eq],?_⟩
  intro k l g
  rw [(pre_mid _ _).2 k g]
  rw [len_before] at l
  rw [len_mid] at g
  exact positive_run _ l g

theorem last_part (x : Surreal.{u}) (i : Ordinal.{u}) :
    Run (mid x i) (before x (succ i)) false (beta x i) := by
  refine ⟨shorter_of_common (pre_mid _ _) (pre_before _ _) (by
    rw [len_mid,len_before]; exact mid_le_end _ _),by rw [len_before,len_mid,end_eq],?_⟩
  intro k l g
  rw [(pre_before _ _).2 k g]
  rw [len_mid] at l
  rw [len_before] at g
  exact negative_run _ l g

theorem mid_count (x : Surreal.{u}) (i : Ordinal.{u}) :
    count (mid x i) = gamma x i := by
  rw [count,count_pre (pre_mid x i) le_rfl,len_mid,gamma_at_middle]

theorem first_image (law : Law a) (x : Surreal.{u}) (i : Ordinal.{u}) :
    Run (boundary a x i) (Phi a (mid x i)) true (left a x i) := by
  have e : count (before x i) + alpha x i = gamma x i :=
    (first_part x i).count_eq.symm.trans (mid_count _ _)
  have p := law.run (first_part x i)
  simp only [block,if_true,e] at p
  by_cases z : i = 0
  · subst i
    have b : before x 0 = 0 := length_eq_zero_iff.mp (by rw [len_before,start_zero])
    rw [b,root] at p
    have g := ordinal_run (phi a 0)
    have y := g.join p
    simp only [boundary,if_true,left,true_or]
    simp only [gamma,sum_succ,sum_zero,zero_add] at y ⊢
    split at y
    next h => simpa only [h,add_zero] using y
    next h =>
      rw [absorb ((phi_normal a).strictMono (Ordinal.pos_iff_ne_zero.mpr h))] at y
      exact y
  simp only [boundary,if_neg z,left,z,false_or]
  split <;> simp_all

theorem last_image (law : Law a) (x : Surreal.{u}) (i : Ordinal.{u}) :
    Run (Phi a (mid x i)) (Phi a (before x (succ i))) false (right a x i) := by
  have p := law.run (last_part x i)
  rw [mid_count] at p
  exact p


theorem next_sign (h : 0 < a) (p : Extends x y) (g : length (Phi a x) < length (Phi a y)) :
    (word (Phi a y)).plus (length (Phi a x)) = (word y).plus (length x) := by
  have r : Prior x y := ⟨p,fun e => g.ne (congrArg (fun z => length (Phi a z)) e)⟩
  exact (branch (canonical_hierarchy.strict a) r (move_prior h r)).symm

theorem seek_end (r : Run x y s t) (p : Extends y z)
    (c : length y < length z → (word z).plus (length y) = !s) :
    seek (word z) (!s) (length x) = length y := by
  have u := seek_spec (w := word z) (b := !s) (r.pre.1.trans p.1)
  refine le_antisymm (le_of_not_gt fun g =>
    before_seek r.pre.1 g (c (g.trans_le u.2.1))) (le_of_not_gt fun g => ?_)
  have b := (p.2 _ g).symm.trans (r.read _ u.1 g)
  exact Bool.not_ne_self s ((u.2.2 (g.trans_le p.1)).symm.trans b)

theorem middle_image (h : 0 < a) (law : Law a)
    (e : start (word (Phi a x)) i = length (boundary a x i)) :
    middle (word (Phi a x)) i = length (Phi a (mid x i)) := by
  rw [middle,e]
  apply seek_end (first_image law x i) (canonical_hierarchy.prefix h (pre_mid _ _))
  intro g
  rw [next_sign h (pre_mid _ _) g]
  have r : Prior (mid x i) x :=
    ⟨pre_mid _ _,fun b => g.ne (congrArg (fun z => length (Phi a z)) b)⟩
  have u := prior_shorter r
  rw [len_mid] at u ⊢
  exact mid_minus _ u

theorem start_image (h : 0 < a) (law : Law a) (l : i ≤ pairs x) :
    start (word (Phi a x)) i = length (boundary a x i) := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp [boundary]
  | H₂ i ih =>
    rw [start_succ]
    change seek _ true (middle _ i) = _
    rw [middle_image h law (ih ((le_succ _).trans l)),boundary,if_neg (Ordinal.succ_ne_zero _)]
    apply seek_end (last_image law x i) (canonical_hierarchy.prefix h (pre_before _ _))
    intro g
    rw [next_sign h (pre_before _ _) g]
    have r : Prior (before x (succ i)) x :=
      ⟨pre_before _ _,fun b => g.ne (congrArg (fun z => length (Phi a z)) b)⟩
    have u := prior_shorter r
    rw [len_before] at u ⊢
    exact end_plus _ u
  | H₃ i lim ih =>
    have m : Monotone (fun k => length (before x k)) := by
      intro b c g
      simp only [len_before]
      exact start_mono _ g
    have u : UnionAt (fun k : Set.Iio i => before x k.val) (before x i) := by
      constructor
      · intro k
        have g := k.property.trans_le l
        have b : length (before x k) < length (before x (succ k.val)) := by
          rw [len_before,len_before]
          exact advances _ ((active _).mp (g.trans_eq (size_eq_count _).symm))
        have r := b.trans_le (m (succ_le_iff.mpr k.property))
        exact prior_iff.mpr ⟨shorter_of_common (pre_before _ _) (pre_before _ _) r.le,r⟩
      intro j g
      rw [len_before,start_limit _ lim] at g
      obtain ⟨k,b⟩ := Ordinal.lt_iSup.mp g
      exact ⟨k,by rw [len_before]; exact b⟩
    rw [boundary,if_neg lim.pos.ne',(law.cont lim u).size,start_limit _ lim]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro k
      rw [ih _ k.property (k.property.le.trans l),boundary]
      refine le_trans ?_ (Ordinal.le_iSup (fun j : Set.Iio i => length (Phi a (before x j))) k)
      split
      · simp
      exact le_rfl
    apply Ordinal.iSup_le
    intro k
    have g := lim.succ_lt k.property
    refine le_trans ?_ (Ordinal.le_iSup (fun j : Set.Iio i =>
      start (word (Phi a x)) j) ⟨_,g⟩)
    rw [ih _ g (g.le.trans l),boundary,if_neg (Ordinal.succ_ne_zero _)]
    exact (canonical_hierarchy.prefix h (shorter_of_common (pre_before _ _)
      (pre_before _ _) (m (le_succ k.val)))).1


theorem pair_counts (h : 0 < a) (law : Law a) (hx : x ≠ 0) :
    pairs (Phi a x) = pairs x := by
  have test (y : Surreal.{u}) (j : Ordinal.{u}) :
      j < pairs y ↔ start (word y) j < length y := by
    rw [Dissertation.B045.phi,← size_eq_count]; exact active _
  have fin : before x (pairs x) = x := by
    apply prefix_unique (pre_before x _) (extends_refl x)
    rw [len_before,Dissertation.B045.phi,← size_eq_count,start_size]; rfl
  have ne : pairs x ≠ 0 := by
    intro e
    apply hx
    exact length_eq_zero_iff.mp (by
      have r := len_before x (pairs x)
      rw [fin,e,start_zero] at r
      exact r)
  apply le_antisymm <;> apply le_of_not_gt <;> intro g
  · have l := (test _ _).mp g
    rw [start_image h law le_rfl,boundary,if_neg ne,fin] at l
    exact lt_irrefl _ l
  have l := (test _ _).mp g
  have p := move_prior h (prior_iff.mpr ⟨pre_before x _,(len_before _ _).trans_lt l⟩)
  have b := prior_shorter p
  have e := start_image h law g.le
  rw [boundary] at e
  have w : start (word (Phi a x)) (pairs (Phi a x)) = length (Phi a x) := by
    rw [Dissertation.B045.phi,← size_eq_count,start_size]; rfl
  rw [w] at e
  split at e
  · rw [length_zero] at e
    exact b.not_le (e.trans_le (Ordinal.zero_le _))
  exact b.ne e.symm

theorem pair_lengths (h : 0 < a) (law : Law a) (l : i < pairs x) :
    alpha (Phi a x) i = left a x i ∧ beta (Phi a x) i = right a x i := by
  have u := start_image h law l.le
  have v := start_image h law (succ_le_iff.mpr l)
  rw [boundary,if_neg (Ordinal.succ_ne_zero _)] at v
  rw [alpha,beta,middle_image h law u,u,v]
  constructor
  · rw [(first_image law x i).size,Ordinal.add_sub_cancel]
  rw [(last_image law x i).size,Ordinal.add_sub_cancel]

theorem formula (base : BaseRule.{u}) (h : 0 < a) (hx : x ≠ 0) :
    Phi a x = joinPairs (left a x) (right a x) (pairs x) := by
  have law := hierarchy base a
  have r := reconstruction (Phi a x)
  rw [pair_counts h law hx] at r
  rw [← r]
  let y := Phi a x
  have e (k) (hk : k ≤ pairs x) :
      offsets (alpha y) (beta y) k = offsets (left a x) (right a x) k :=
    sum_agree fun j g => congrArg₂ (· + ·) (pair_lengths h law (g.trans_le hk)).1
      (pair_lengths h law (g.trans_le hk)).2
  have m := (length_joinPairs (alpha y) (beta y) (pairs x)).trans
    ((e _ le_rfl).trans (length_joinPairs _ _ _).symm)
  refine prefix_unique ⟨m.le,?_⟩ (extends_refl _) m
  intro k b
  rw [Bool.eq_iff_iff,read_joinPairs (b.trans_eq (length_joinPairs _ _ _)),
    read_joinPairs ((b.trans_eq m).trans_eq (length_joinPairs _ _ _))]
  apply exists_congr
  intro j
  apply and_congr_right
  intro g
  rw [e _ g.le,(pair_lengths h law g).1]

end Dissertation.Phase2.Signs.Stretch
