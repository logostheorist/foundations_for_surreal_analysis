import SurrealAnalysis.Pairs.Dyadic
import SurrealAnalysis.Pairs.Long

/-! Connect the separate six-bit computation to the actual address. -/
noncomputable section
universe u
namespace Dissertation.B045.Dyadic
open Address Ordinal Order
open Dissertation.B060 (length length_zero numericBirthdays)
open SetTheory

theorem one_length : length (1 : Surreal.{u}) = 1 := by
  have u : length (1 : Surreal.{u}) ≤ 1 :=
    csInf_le' (s := numericBirthdays 1) ⟨⟨1,PGame.numeric_one⟩,rfl,PGame.birthday_one⟩
  have v : (word (0:Surreal.{u})).Prefix (word 1) :=
    min_prefix (.inl ⟨le_rfl,zero_le_one,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩)
  refine u.antisymm (one_le_iff_pos.mpr ?_)
  by_contra! l
  exact (zero_ne_one : (0 : Surreal.{u}) ≠ 1)
    (prefix_unique v ⟨le_rfl,fun _ _ => rfl⟩ (by rw [length_zero]; exact (Ordinal.zero_le _).antisymm l))

theorem half_gap (n : ℕ) : Gap (Surreal.powHalf.{u} n) (Surreal.powHalf n) := by
  induction n with
  | zero =>
    rw [Surreal.powHalf_zero]
    intro y l
    rw [one_length]
    by_contra! f
    have t : length y = 0 := (not_lt.mp (mt one_le_iff_pos.mpr (not_le.mpr f))).antisymm (Ordinal.zero_le _)
    have h : y = 0 := prefix_unique (z := y) ⟨le_rfl,fun _ _ => rfl⟩
      (by constructor
          · change length 0 ≤ length y; rw [length_zero]; exact Ordinal.zero_le _
          · intro i u; change i < length 0 at u; rw [length_zero] at u
            exact ((not_le_of_gt u) (Ordinal.zero_le _)).elim)
      (by rw [length_zero]; exact t)
    simp [h] at l
  | succ n ih =>
    intro y l
    have eq := Surreal.double_powHalf_succ_eq_powHalf.{u} n
    rw [abs_lt] at l
    have p : 0 < y := by linarith
    have r : y < Surreal.powHalf n := by linarith
    let t := min y (Surreal.powHalf n-y)
    have v : 0 < t := lt_min p (sub_pos.mpr r)
    have a : t ≤ y := min_le_left _ _
    have b : t ≤ Surreal.powHalf n-y := min_le_right _ _
    have m : Minimal t (Surreal.powHalf n+Surreal.powHalf n-t) (Surreal.powHalf n) :=
      ⟨a.trans r.le,by linarith,fun z u w => ih z (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩
    exact (bisect v (by rw [← two_mul,eq]) m (by linarith)).2.2 y a (by linarith)

theorem snoc (w : List Bool) (b : Bool) :
    value.{u} (w ++ [b]) = value w +
      (if b then Surreal.powHalf (w.length+2) else -Surreal.powHalf (w.length+2)) := by
  induction w with
  | nil =>
    have h := Surreal.double_powHalf_succ_eq_powHalf.{u} 1
    have r : Surreal.powHalf.{u} 1 = value [] := rfl
    have t := step.{u} b []
    cases b <;> simp at t ⊢ <;> linarith only [h,r,t,start.{u}]
  | cons c w ih =>
    have a := step.{u} c (w++[b])
    have v := step.{u} c w
    have m := Surreal.double_powHalf_succ_eq_powHalf.{u} (w.length+2)
    rw [ih] at a
    simp only [List.cons_append,List.length_cons,Nat.add_right_comm w.length 1 2]
    split_ifs at a v ⊢ <;> linarith

theorem gap_value (w : List Bool) :
    Gap (Surreal.powHalf.{u} (w.length+1)) (value w) := by
  induction w using List.reverseRecOn with
  | nil => exact half_gap 1
  | append_singleton w b ih =>
    rw [snoc,List.length_append,List.length_singleton]
    have h := Surreal.double_powHalf_succ_eq_powHalf.{u} (w.length+1)
    have p : 0 < Surreal.powHalf.{u} (w.length+2) := PGame.powHalf_pos _
    apply (ih.mono (by linarith only [p,h])).add
    split
    · exact half_gap _
    · exact (half_gap _).neg

theorem unit_interval {a b t r : Surreal.{u}} (g : Gap r t)
    (l : t-r = a) (u : t+r = b) (p : 0 < r)
    (n : Ordinal.{u}) (ha : length a ≤ n) (hb : length b ≤ n) : length t ≤ succ n := by
  obtain ⟨f,hf,ef⟩ := Dissertation.B060.length_eq_numericBirthday a
  obtain ⟨s,hs,es⟩ := Dissertation.B060.length_eq_numericBirthday b
  let v : PGame.{u} := ⟨PUnit,PUnit,fun _ => f.val,fun _ => s.val⟩
  have nv : v.Numeric := by
    refine PGame.Numeric.mk (x := v) (fun _ _ => ?_) (fun _ => f.property) (fun _ => s.property)
    have w : a < b := by linarith
    rw [← hf,← hs] at w; exact w
  have left : a < Surreal.mk v nv := by rw [← hf]; exact Surreal.mk_moveLeft_lt_mk nv PUnit.unit
  have right : Surreal.mk v nv < b := by rw [← hs]; exact Surreal.mk_lt_mk_moveRight nv PUnit.unit
  refine (g (Surreal.mk v nv) (abs_lt.mpr ⟨by linarith only [l,left],by linarith only [u,right]⟩)).trans ?_
  apply (csInf_le' (s := numericBirthdays (Surreal.mk v nv)) ⟨⟨v,nv⟩,rfl,rfl⟩).trans
  by_contra! k
  rcases PGame.lt_birthday_iff.mp k with ⟨_,h⟩|⟨_,h⟩
  · exact (not_le_of_gt (lt_succ n)) (h.trans (ef.le.trans ha))
  · exact (not_le_of_gt (lt_succ n)) (h.trans (es.le.trans hb))

theorem binary_step (w : List Bool) (b : Bool) :
    (word (value.{u} w)).Prefix (word (value (w++[b]))) ∧
    (word (value.{u} (w++[b]))).plus (length (value w)) = b ∧
    length (value.{u} w) < length (value (w++[b])) := by
  have p : 0 < Surreal.powHalf.{u} (w.length+2) := PGame.powHalf_pos _
  have h := Surreal.double_powHalf_succ_eq_powHalf.{u} (w.length+1)
  have g : (word (value.{u} w)).Prefix (word (value (w++[b]))) := by
    apply (gap_value w).to_prefix
    rw [snoc,add_sub_cancel_left]
    split <;> simp only [abs_neg,abs_of_pos p] <;> linarith
  have l : length (value.{u} w) < length (value (w++[b])) :=
    lt_of_le_of_ne g.1 (fun eq => by
      have t := prefix_unique g ⟨le_rfl,fun _ _ => rfl⟩ eq
      rw [snoc] at t; split at t <;> linarith)
  refine ⟨g,?_,l⟩
  cases b
  · have v := hidden g (by rw [snoc]; simp only [Bool.false_eq_true,if_false]; linarith)
    rw [Word.sym,if_pos (show length (value w) < (word (value.{u} (w++[false]))).len from l)] at v
    split at v <;> simp_all
  · have v := visible g (by rw [snoc]; simp only [if_true]; linarith)
    rw [Word.sym,if_pos (show length (value w) < (word (value.{u} (w++[true]))).len from l)] at v
    split at v <;> simp_all

theorem binary_length (w : List Bool) :
    let n := ((w.length+2:ℕ):Ordinal.{u})
    length (value w) = n ∧
    length (value w - Surreal.powHalf (w.length+1)) ≤ n ∧
    length (value w + Surreal.powHalf (w.length+1)) ≤ n := by
  induction w using List.reverseRecOn with
  | nil =>
    have h := start.{u}
    have r : Surreal.powHalf.{u} 1 = value [] := rfl
    have l : value.{u} [] - Surreal.powHalf 1 = 0 := by rw [r,_root_.sub_self]
    have u : value.{u} [] + Surreal.powHalf 1 = 1 := by linarith
    have p := (inside.{u} []).1
    have q := (inside.{u} []).2
    have a := unit_interval (gap_value.{u} []) l u p 1
      (by rw [length_zero]; exact zero_le_one) one_length.le
    have t : (word (1:Surreal.{u})).Prefix (word (value [])) :=
      by
        have f := half_gap.{u} 0
        rw [Surreal.powHalf_zero] at f
        exact f.to_prefix (abs_lt.mpr ⟨by linarith,by linarith⟩)
    have b : length (1:Surreal.{u}) < length (value []) := lt_of_le_of_ne t.1
      (fun e => q.ne.symm (prefix_unique t ⟨le_rfl,fun _ _ => rfl⟩ e))
    rw [one_length] at b
    simp only [List.length_nil,zero_add,l,u,length_zero,one_length,Nat.cast_ofNat]
    rw [← one_add_one_eq_two,Ordinal.add_one_eq_succ]
    exact ⟨a.antisymm (succ_le_of_lt b),Ordinal.zero_le _,b.le.trans a⟩
  | append_singleton w b ih =>
    obtain ⟨eq,l,r⟩ := ih
    let n := ((w.length+2:ℕ):Ordinal.{u})
    have u := (binary_step.{u} w b).2.2
    rw [eq] at u
    have s : (↑((w++[b]).length+2:ℕ):Ordinal.{u}) = succ n := by
      simp only [List.length_append,List.length_singleton,show w.length+1+2 = w.length+2+1 by omega,
        Nat.cast_succ]; rfl
    have h := Surreal.double_powHalf_succ_eq_powHalf.{u} (w.length+1)
    have m : length (value.{u} (w++[b]) - Surreal.powHalf ((w++[b]).length+1)) ≤ n ∧
        length (value.{u} (w++[b]) + Surreal.powHalf ((w++[b]).length+1)) ≤ n := by
      rw [snoc,List.length_append,List.length_singleton]
      split
      · rw [add_sub_cancel_right,show value.{u} w + Surreal.powHalf (w.length+2) +
          Surreal.powHalf (w.length+1+1) = value w + Surreal.powHalf (w.length+1) by linarith]
        exact ⟨eq.le,r⟩
      · rw [show value.{u} w + -Surreal.powHalf (w.length+2) - Surreal.powHalf (w.length+1+1) =
          value w - Surreal.powHalf (w.length+1) by linarith,
          show value.{u} w + -Surreal.powHalf (w.length+2) + Surreal.powHalf (w.length+1+1) =
            value w by abel]
        exact ⟨l,eq.le⟩
    rw [s]
    exact ⟨(unit_interval (gap_value _) rfl rfl (PGame.powHalf_pos _) n m.1 m.2).antisymm
      (succ_le_of_lt u),m.1.trans (le_succ _),m.2.trans (le_succ _)⟩

end Dissertation.B045.Dyadic
