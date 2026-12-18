import SurrealAnalysis.Majorants.Equality
import SurrealAnalysis.Pairs.Binary

/-! B104. Use actual birthday addresses, with 0 for minus, 1 for end,
2 for plus. All rational equalities are stated after clearing denominators. -/
noncomputable section
universe u
namespace Dissertation.B104
open Ordinal Dissertation.B045 Address Dyadic Dissertation.B049 Dissertation.SurdReview
open Dissertation.B060 (length length_ordinal length_zero)
open scoped NaturalOps

def second (x : Surreal.{u}) := sInf {i : Ordinal.{u} | alpha x ≤ i ∧ (word x).sym i ≠ 0}
def gammaOne (x : Surreal.{u}) := alpha x + sInf {i : Ordinal.{u} | (word x).sym (second x + i) ≠ 2}

theorem runs {x : Surreal.{u}} {a k e : Ordinal.{u}} (ha : alpha x = a) (ak : a ≤ k)
    (minus : ∀ i, a ≤ i → i < k → (word x).sym i = 0)
    (start : (word x).sym k ≠ 0)
    (plus : ∀ i < e, (word x).sym (k+i) = 2)
    (finish : (word x).sym (k+e) ≠ 2) : gammaOne x = a + e := by
  have h : second x = k := by
    apply IsLeast.csInf_eq
    exact ⟨⟨ha.le.trans ak,start⟩,fun i hi => le_of_not_gt fun l =>
      hi.2 (minus i (ha.ge.trans hi.1) l)⟩
  rw [gammaOne,ha,h]
  exact congrArg (a + ·) (IsLeast.csInf_eq
    (show IsLeast {i : Ordinal.{u} | (word x).sym (k+i) ≠ 2} e from
      ⟨finish,fun i hi => le_of_not_gt fun l => hi (plus i l)⟩))

theorem alpha_one {x : Surreal.{u}} (h : 0 < x) (l : x ≤ 1) : alpha x = 1 := by
  rw [cell,emb_unit]
  exact ⟨l,fun i hi => by rwa [lt_one_iff_zero.mp hi,emb_zero]⟩

theorem two_val : toSurreal (2:Ordinal.{u}) = 2 := by
  rw [← Ordinal.succ_one,emb_succ,emb_unit,one_add_one_eq_two]

theorem alpha_two {x : Surreal.{u}} (h : 1 < x) (l : x ≤ 2) : alpha x = 2 := by
  rw [cell,two_val,← Ordinal.succ_one,below_succ,emb_unit]
  exact ⟨l,h⟩

/-- A dyadic center, with its two older neighbors. -/
structure Node (t r : Surreal.{u}) (n : ℕ) : Prop where
  gap : Gap r t
  len : length t = n
  lo : length (t-r) ≤ n
  hi : length (t+r) ≤ n

variable {x t r q : Surreal.{u}} {n : ℕ}

theorem Node.up (h : Node t r n) (l : t < x) (v : x < t+r) :
    (word x).sym n = 2 := by
  rw [← h.len]
  exact visible (h.gap.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)) l

theorem Node.down (h : Node t r n) (l : t-r < x) (v : x < t) :
    (word x).sym n = 0 := by
  rw [← h.len]
  exact hidden (h.gap.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)) v

theorem Node.step (h : Node t r n) (g : Gap q q) (p : 0 < q) (e : 2*q = r)
    (side : x = t+q ∨ x = t-q) : Node x q (n+1) := by
  have a := h.gap.mono (show q ≤ r by linarith)
  have b : Gap q x := by
    rcases side with rfl|rfl
    · exact a.add g
    · rw [sub_eq_add_neg]; exact a.add g.neg
  have l : length (x-q) ≤ n ∧ length (x+q) ≤ n := by
    rcases side with rfl|rfl
    · rw [_root_.add_sub_cancel_right,show t+q+q=t+r by linarith]
      exact ⟨h.len.le,h.hi⟩
    · rw [_root_.sub_add_cancel,show t-q-q=t-r by linarith]
      exact ⟨h.lo,h.len.le⟩
  have lt : length t < length x := by
    have pr : (word t).Prefix (word x) := h.gap.to_prefix
      (abs_lt.mpr (by rcases side with rfl|rfl <;> constructor <;> linarith))
    refine lt_of_le_of_ne pr.1 fun eq => ?_
    have z := prefix_unique pr ⟨le_rfl,fun _ _ => rfl⟩ eq
    rcases side with rfl|rfl <;> linarith
  rw [h.len] at lt
  refine ⟨b,?_,l.1.trans ?_,l.2.trans ?_⟩ <;> rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
  · exact (unit_interval b rfl rfl p _ l.1 l.2).antisymm (Order.succ_le_of_lt lt)
  · exact Order.le_succ _
  · exact Order.le_succ _

theorem half : Node (Surreal.powHalf.{u} 1) (Surreal.powHalf.{u} 1) 2 := by
  simpa only [List.length_nil,Nat.zero_add,value] using
    (show Node (value.{u} []) (Surreal.powHalf.{u} 1) 2 from
      ⟨half_gap 1,(binary_length []).1,(binary_length []).2.1,(binary_length []).2.2⟩)

theorem one_gap : Gap 1 (1:Surreal.{u}) := by simpa using half_gap.{u} 0

theorem three : Node (1+Surreal.powHalf.{u} 1) (Surreal.powHalf.{u} 1) 3 := by
  have d : 2*Surreal.powHalf.{u} 1 = 1 := start
  have v : 0 < Surreal.powHalf.{u} 1 := by linarith
  have g := (one_gap.mono (show Surreal.powHalf.{u} 1 ≤ 1 by linarith)).add (half_gap 1)
  have a : 1+Surreal.powHalf.{u} 1-Surreal.powHalf.{u} 1 = 1 := _root_.add_sub_cancel_right _ _
  have b : 1+Surreal.powHalf.{u} 1+Surreal.powHalf.{u} 1 = 2 := by linarith
  have hl : length (2:Surreal.{u}) = 2 := by rw [← two_val,length_ordinal]
  have l : length (2:Surreal.{u}) < length (1+Surreal.powHalf.{u} 1) := by
    have pr : (word (2:Surreal.{u})).Prefix (word (1+Surreal.powHalf.{u} 1)) := by
      have g2 : Gap 1 (2:Surreal.{u}) := by simpa only [one_add_one_eq_two] using one_gap.add one_gap
      exact g2.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)
    refine lt_of_le_of_ne pr.1 fun eq => ?_
    have z := prefix_unique pr ⟨le_rfl,fun _ _ => rfl⟩ eq
    linarith
  rw [hl] at l
  have le : length (1:Surreal.{u}) ≤ 2 := one_length.le.trans (by exact_mod_cast (by decide : (1:ℕ) ≤ 2))
  have u := unit_interval g a b v 2 le hl.le
  have e : Order.succ (2:Ordinal.{u}) = 3 := by rw [← Ordinal.add_one_eq_succ]; norm_num
  refine ⟨g,?_,?_,?_⟩
  · simpa only [e,Nat.cast_ofNat] using u.antisymm (Order.succ_le_of_lt l)
  · rw [a,one_length]; exact_mod_cast (by decide : (1:ℕ) ≤ 3)
  · rw [b,hl]; exact_mod_cast (by decide : (2:ℕ) ≤ 3)

abbrev dy (i : ℕ) : Surreal.{u} := Surreal.powHalf i

theorem twice (i : ℕ) : 2 * dy.{u} (i+1) = dy i :=
  Surreal.double_powHalf_succ_eq_powHalf i

theorem Node.right {i : ℕ} (h : Node t (dy i) n) :
    Node (t + dy (i+1)) (dy (i+1)) (n+1) :=
  h.step (half_gap _) (SetTheory.PGame.powHalf_pos _) (twice _) (.inl rfl)

theorem Node.left {i : ℕ} (h : Node t (dy i) n) :
    Node (t - dy (i+1)) (dy (i+1)) (n+1) :=
  h.step (half_gap _) (SetTheory.PGame.powHalf_pos _) (twice _) (.inr rfl)

theorem digits : 2 * dy.{u} 1 = 1 ∧ 4 * dy.{u} 2 = 1 ∧ 8 * dy.{u} 3 = 1 ∧
    16 * dy.{u} 4 = 1 ∧ 32 * dy.{u} 5 = 1 := by
  have a : 2 * dy.{u} 1 = 1 := start
  have b : 2 * dy.{u} 2 = dy 1 := twice 1
  have c : 2 * dy.{u} 3 = dy 2 := twice 2
  have d : 2 * dy.{u} 4 = dy 3 := twice 3
  have e : 2 * dy.{u} 5 = dy 4 := twice 4
  refine ⟨a,?_,?_,?_,?_⟩ <;> linarith

theorem half_count : gammaOne (dy.{u} 1) = 1 := by
  have a := digits.{u}.1
  have h : (word (dy.{u} 1)).sym 1 = 0 := by
    rw [← one_length]
    exact hidden (one_gap.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)) (by linarith)
  have endp : (word (dy.{u} 1)).sym 2 = 1 := by
    have l : length (dy.{u} 1) = 2 := half.len
    rw [← l,stop]
  rw [← add_zero (1:Ordinal.{u})]
  apply runs (k := 2) (alpha_one (by linarith) (by linarith))
    (by exact_mod_cast (by decide : (1:ℕ) ≤ 2))
  · intro i lo hi
    rw [← Ordinal.succ_one,Order.lt_succ_iff] at hi
    rwa [hi.antisymm lo]
  · rw [endp]; decide
  · exact fun i hi => (hi.not_le (Ordinal.zero_le i)).elim
  · rw [add_zero,endp]; decide

theorem b_count (l : 5 < 8*x) (r : 4*x < 3) :
    alpha x = 1 ∧ gammaOne x = 2 := by
  obtain ⟨a,b,_,_,_⟩ := digits.{u}
  have a1 := alpha_one (x := x) (by linarith) (by linarith)
  have i1 : (word x).sym 1 = 0 := by
    rw [← one_length]
    exact hidden (one_gap.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)) (by linarith)
  have i2 : (word x).sym 2 = 2 :=
    (show Node (dy 1) (dy 1) 2 from half).up (by linarith) (by linarith)
  have i3 : (word x).sym 3 = 0 :=
    (show Node (dy 1 + dy 2) (dy 2) 3 from half.right).down (by linarith) (by linarith)
  refine ⟨a1,?_⟩
  rw [← one_add_one_eq_two]
  apply runs (k := 2) a1 (by exact_mod_cast (by decide : (1:ℕ) ≤ 2))
  · intro i lo hi
    rw [← Ordinal.succ_one,Order.lt_succ_iff] at hi
    rwa [hi.antisymm lo]
  · rw [i2]; decide
  · intro i hi
    rwa [lt_one_iff_zero.mp hi,add_zero]
  · rw [show (2:Ordinal.{u})+1=3 by norm_num,i3]; decide

abbrev z0 : Surreal.{u} := 1 + dy 1 - dy 2 - dy 3
abbrev z1 : Surreal.{u} := z0 + dy 4
abbrev z2 : Surreal.{u} := z1 + dy 5
theorem n4 : Node (1 + dy.{u} 1 - dy 2) (dy 2) 4 := three.left
theorem n5 : Node z0.{u} (dy 3) 5 := n4.left
theorem n6 : Node z1.{u} (dy 4) 6 := n5.right
theorem n7 : Node z2.{u} (dy 5) 7 := n6.right

theorem z_count {e : Ordinal.{u}} (l : 9 < 8*x) (r : 4*x < 5)
    (p : ∀ i < e, (word x).sym (5+i) = 2) (q : (word x).sym (5+e) ≠ 2) :
    alpha x = 2 ∧ gammaOne x = 2 + e := by
  obtain ⟨a,b,c,_,_⟩ := digits.{u}
  have h := alpha_two (x := x) (by linarith) (by linarith)
  have i2 : (word x).sym 2 = 0 := by
    have g : Gap 1 (2:Surreal.{u}) := by simpa only [one_add_one_eq_two] using one_gap.add one_gap
    have e : length (2:Surreal.{u}) = 2 := by rw [← two_val,length_ordinal]
    rw [← e]
    exact hidden (g.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)) (by linarith)
  have i3 : (word x).sym 3 = 0 :=
    (show Node (1+dy 1) (dy 1) 3 from three).down (by linarith) (by linarith)
  have i4 : (word x).sym 4 = 0 := n4.down (by linarith) (by linarith)
  have i5 : (word x).sym 5 = 2 := n5.up (by unfold z0; linarith) (by unfold z0; linarith)
  refine ⟨h,runs h (k := 5) (by exact_mod_cast (by decide : (2:ℕ) ≤ 5)) ?_ (by rw [i5]; decide) p q⟩
  intro i lo hi
  obtain ⟨j,rfl⟩ := lt_omega0.mp (hi.trans (nat_lt_omega0 5))
  have u : 2 ≤ j := by exact_mod_cast lo
  have v : j < 5 := by exact_mod_cast hi
  have h : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h with rfl|rfl|rfl <;> first | exact i2 | exact i3 | exact i4

theorem finite_witness :
    ∃ a b : Surreal.{u}, 2*a = 1 ∧ 32*b = 23 ∧ 32*(a+b) = 39 ∧
      gammaOne a = 1 ∧ gammaOne b = 2 ∧ gammaOne (a+b) = 4 ∧
      gammaOne a ♯ gammaOne b < gammaOne (a+b) := by
  obtain ⟨a,b,c,d,e⟩ := digits.{u}
  have v : 32*z2.{u} = 39 := by unfold z2 z1 z0; linarith
  have u : 32*(z2.{u}-dy 1) = 23 := by linarith
  have t := (b_count (x := z2.{u}-dy 1) (by linarith) (by linarith)).2
  have h : gammaOne z2.{u} = 2 + 2 := by
    apply (z_count (e := 2) (x := z2.{u}) (by linarith) (by linarith) ?_ ?_).2
    · intro i hi
      rw [← Ordinal.succ_one,Order.lt_succ_iff] at hi
      rcases hi.eq_or_lt with rfl|l
      · rw [show (5:Ordinal.{u})+1=6 by norm_num]
        exact n6.up (by unfold z2; linarith) (by unfold z2; linarith)
      · rw [lt_one_iff_zero.mp l,add_zero]
        exact n5.up (by unfold z2 z1; linarith) (by unfold z2 z1; linarith)
    · have f : length z2.{u} = 7 := n7.len
      rw [show (5:Ordinal.{u})+2=7 by norm_num,← f,stop]; decide
  refine ⟨dy 1,z2-dy 1,a,u,?_⟩
  rw [show dy.{u} 1 + (z2-dy 1) = z2 by abel,v,t,half_count,h,one_nadd,← Ordinal.add_one_eq_succ]
  norm_num
  exact_mod_cast (by decide : (3:ℕ) < 4)

/-- Append an arbitrary nonempty ordinal run to the actual address of 9/8. -/
theorem extension (e : Ordinal.{u}) (he : 0 < e) :
    ∃ z : Surreal.{u}, 9 < 8*z ∧ 4*z < 5 ∧ alpha z = 2 ∧ gammaOne z = 2 + e := by
  classical
  let w : Word.{u} := ⟨5+e,fun i => if i < 5 then (word z0).plus i else true⟩
  obtain ⟨z,hz,matchw⟩ := realise_prefix w w.len le_rfl
  have len : length z0.{u} = 5 := n5.len
  have lt : (5:Ordinal.{u}) < w.len := (lt_add_of_pos_right _ he)
  have same (i : Ordinal.{u}) (hi : i < 5) : (word z0).sym i = (word z).sym i := by
    rw [matchw i (hi.trans lt),Word.sym,Word.sym,if_pos (show i < (word z0).len from
      hi.trans_eq len.symm),if_pos (hi.trans lt)]
    simp only [w,if_pos hi]
  have plus (i : Ordinal.{u}) (hi : i < e) : (word z).sym (5+i) = 2 := by
    have l : 5+i < w.len := add_lt_add_left hi _
    rw [matchw _ l,Word.sym,if_pos l]
    simp only [w,if_neg (not_lt.mpr (Ordinal.le_add_right 5 i)),if_true]
  have l : z0 < z := by
    apply Address.compare.mp
    refine ⟨5,same,?_⟩
    have u := plus 0 he
    rw [add_zero] at u
    rw [u,← len,stop]; decide
  obtain ⟨a,b,c,_,_⟩ := digits.{u}
  let t := 1+dy.{u} 1-dy 2
  have h4 : length t = 4 := n4.len
  have pr : (word t).Prefix (word z0) :=
    n4.gap.to_prefix (abs_lt.mpr (by unfold z0; constructor <;> linarith))
  have r : z < t := by
    apply Address.compare.mp
    refine ⟨length t,?_,?_⟩
    · intro i hi
      rw [← same i (hi.trans (by rw [h4]; exact_mod_cast (by decide : (4:ℕ) < 5)))]
      rw [Word.sym,Word.sym,if_pos (hi.trans_le pr.1),if_pos (show i < (word t).len from hi),pr.2 _ hi]
    · rw [← same _ (by rw [h4]; exact_mod_cast (by decide : (4:ℕ) < 5)),
        hidden pr (by unfold t z0; linarith),stop]
      decide
  have lo : 9 < 8*z := by unfold z0 at l; linarith
  have up : 4*z < 5 := by unfold t at r; linarith
  refine ⟨z,lo,up,z_count lo up plus ?_⟩
  change (word z).sym w.len ≠ 2
  rw [← hz,stop]; decide

theorem family (e : Ordinal.{u}) (he : 0 < e) :
    ∃ a b : Surreal.{u}, 0 < a ∧ 0 < b ∧ gammaOne a = 1 ∧ gammaOne b = 2 ∧
      gammaOne (a+b) = 2 + e ∧ alpha (a+b) = alpha a ♯ alpha b := by
  obtain ⟨z,l,r,h,g⟩ := extension e he
  have a := digits.{u}.1
  obtain ⟨v,t⟩ := b_count (x := z-dy 1) (by linarith) (by linarith)
  refine ⟨dy 1,z-dy 1,by linarith,by linarith,half_count,t,?_⟩
  rw [show dy.{u} 1 + (z - dy 1) = z by abel,g,h,v,
    alpha_one (x := dy.{u} 1) (by linarith) (by linarith),one_nadd,Ordinal.succ_one]
  exact ⟨rfl,rfl⟩

theorem no_bound (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) :
    ∃ a b : Surreal.{u}, 0 < a ∧ 0 < b ∧ alpha (a+b) = alpha a ♯ alpha b ∧
      F (gammaOne a) (gammaOne b) < gammaOne (a+b) := by
  obtain ⟨a,b,l,r,g,h,s,t⟩ := family _ (Ordinal.succ_pos (F 1 2))
  refine ⟨a,b,l,r,t,?_⟩
  rw [g,h,s]
  exact (Order.lt_succ _).trans_le (Ordinal.le_add_left _ _)

end Dissertation.B104
