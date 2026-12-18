import SurrealAnalysis.Pairs.P2Measures
import SurrealAnalysis.Fields.P2CuestaField

/-! §2.6. Binary pair counts above arbitrary natural numbers,
then the specific product immediately preceding thm:pair-product. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Dyadic
open Dissertation.B046 (nat_word)
open Dissertation.B060 (length length_add_le)
open Ordinal _root_.Order
open scoped NaturalOps Classical Dissertation.Phase2.Cuesta

def shifted (n : ℕ) (w : List Bool) : Surreal.{u} := n + value w

theorem nat_gap (n : ℕ) : Gap 1 (n:Surreal.{u}) := by
  have h := (half_gap.{u} 0).nat n
  rwa [Surreal.powHalf_zero,mul_one] at h

theorem shifted_step (n : ℕ) (w : List Bool) (b : Bool) :
    (word (shifted.{u} n w)).Prefix (word (shifted n (w++[b]))) ∧
    (word (shifted.{u} n (w++[b]))).plus (length (shifted n w)) = b ∧
    length (shifted.{u} n w) < length (shifted n (w++[b])) := by
  have small : Surreal.powHalf.{u} (w.length+1) ≤ 1 := by
    induction w.length with
    | zero => exact (inside.{u} []).2.le
    | succ i ih =>
      have eq := Surreal.double_powHalf_succ_eq_powHalf.{u} (i+1)
      linarith
  have p : 0 < Surreal.powHalf.{u} (w.length+2) := SetTheory.PGame.powHalf_pos _
  have eq := Surreal.double_powHalf_succ_eq_powHalf.{u} (w.length+1)
  have e : shifted.{u} n (w++[b]) = shifted n w +
      (if b then Surreal.powHalf (w.length+2) else -Surreal.powHalf (w.length+2)) := by
    rw [shifted,shifted,snoc,add_assoc]
  have g : (word (shifted.{u} n w)).Prefix (word (shifted n (w++[b]))) := by
    apply (((nat_gap n).mono small).add (gap_value w)).to_prefix
    rw [e,shifted,add_sub_cancel_left]
    split <;> simp only [abs_neg,abs_of_pos p] <;> linarith
  have l : length (shifted.{u} n w) < length (shifted n (w++[b])) :=
    lt_of_le_of_ne g.1 (fun t => by
      have k := prefix_unique g ⟨le_rfl,fun _ _ => rfl⟩ t
      rw [e] at k; split at k <;> linarith)
  refine ⟨g,?_,l⟩
  cases b
  · have v := hidden g (by rw [e]; simp only [Bool.false_eq_true,if_false]; linarith)
    rw [Word.sym,if_pos (show length (shifted n w) < (word (shifted.{u} n (w++[false]))).len from l)] at v
    split at v <;> simp_all
  · have v := visible g (by rw [e]; simp only [if_true]; linarith)
    rw [Word.sym,if_pos (show length (shifted n w) < (word (shifted.{u} n (w++[true]))).len from l)] at v
    split at v <;> simp_all

theorem initial_shift (n : ℕ) :
    (word ((n+1:ℕ):Surreal.{u})).Prefix (word (shifted n [])) ∧
    (word (shifted.{u} n [])).plus ((n+1:ℕ):Ordinal.{u}) = false ∧
    ((n+1:ℕ):Ordinal.{u}) < length (shifted.{u} n []) := by
  have l := (inside.{u} []).1
  have h := (inside.{u} []).2
  have k := (nat_word.{u} (n+1)).1
  have p : (word ((n+1:ℕ):Surreal.{u})).Prefix (word (shifted n [])) :=
    (nat_gap _).to_prefix (abs_lt.mpr (by rw [Nat.cast_succ,shifted]; constructor <;> linarith))
  have u : shifted.{u} n [] < ((n+1:ℕ):Surreal.{u}) := by rw [shifted,Nat.cast_succ]; linarith
  have v := hidden p u
  have t : ((n+1:ℕ):Ordinal.{u}) < length (shifted.{u} n []) := by
    rw [← k]
    exact lt_of_le_of_ne p.1 (fun q => u.ne (prefix_unique p ⟨le_rfl,fun _ _ => rfl⟩ q).symm)
  refine ⟨p,?_,t⟩
  rw [k,Word.sym,if_pos (show ((n+1:ℕ):Ordinal.{u}) < (word (shifted.{u} n [])).len from t)] at v
  split at v <;> simp_all

theorem shifted_length (n : ℕ) (w : List Bool) :
    length (shifted.{u} n w) = ((n+(w.length+2):ℕ):Ordinal.{u}) := by
  have ub := length_add_le (n:Surreal.{u}) (value w)
  rw [(nat_word _).1,(binary_length _).1,nadd_nat,← Nat.cast_add] at ub
  apply ub.antisymm
  induction w using List.reverseRecOn with
  | nil =>
    change ((n+1+1:ℕ):Ordinal.{u}) ≤ _
    rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
    exact succ_le_of_lt (initial_shift n).2.2
  | append_singleton w b ih =>
    rw [List.length_append,List.length_singleton,show n+(w.length+1+2) = n+(w.length+2)+1 by omega,
      Nat.cast_succ,Ordinal.add_one_eq_succ]
    apply succ_le_of_lt
    apply lt_of_le_of_lt _ (shifted_step n w b).2.2
    apply ih
    have k := length_add_le (n:Surreal.{u}) (value w)
    rwa [(nat_word _).1,(binary_length _).1,nadd_nat,← Nat.cast_add] at k


theorem portion (n : ℕ) (w : List Bool) (z : Word.{u})
    (p : (word (shifted n w)).Prefix z) :
    (∃ j, length (shifted.{u} n w) = succ j ∧ z.plus j = Dyadic.last w) ∧
    z.rank z.marker (length (shifted.{u} n w)) +
      pending z (length (shifted n w)) (Dyadic.last w) = Dyadic.pairs w := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨q,h,l⟩ := initial_shift.{u} n
    let k := ((n+1 : ℕ) : Ordinal.{u})
    have a : ∀ i < k, z.plus i = true := by
      intro i hi
      have t : i < length ((n+1:ℕ):Surreal.{u}) := hi.trans_eq (nat_word _).1.symm
      rw [← (chain_prefix q p).2 i t]
      have b := (nat_word.{u} (n+1)).2 i t
      rw [Word.sym,if_pos (show i < (word ((n+1:ℕ):Surreal.{u})).len from t)] at b
      split at b <;> simp_all
    have b : z.plus k = false := (p.2 k l).symm.trans h
    have lk : k < z.len := l.trans_le p.1
    have e : length (shifted.{u} n []) = succ k := by
      rw [shifted_length]
      change ((n+1+1:ℕ):Ordinal.{u}) = succ k
      rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
    have m : z.marker k := ⟨fun i v => ⟨i,le_rfl,v,by rw [a i v,b];decide⟩,.inl b⟩
    have g : z.rank z.marker 0 = z.rank z.marker k := by
      apply Word.rank_same (Ordinal.zero_le _) lk.le
      intro i _ hi u
      rcases u.2 with t|t
      · exact Bool.false_ne_true (t.symm.trans (a i hi))
      · exact Bool.false_ne_true (b.symm.trans (t _ hi.le lk))
    refine ⟨⟨k,e,b⟩,?_⟩
    rw [e,Word.rank_next lk,← g]
    simp [pending,Dyadic.last,Dyadic.pairs,rises,m]
  | append_singleton w b ih =>
    obtain ⟨r,s,l⟩ := shifted_step.{u} n w b
    obtain ⟨⟨j,e,a⟩,c⟩ := ih (chain_prefix r p)
    have z' := (p.2 (length (shifted n w)) l).symm.trans s
    have v : Dyadic.last (w++[b]) = b := by simp [Dyadic.last]
    have step : length (shifted.{u} n (w++[b])) = succ (length (shifted n w)) := by
      rw [shifted_length,shifted_length,List.length_append,List.length_singleton,
        show n+(w.length+1+2) = n+(w.length+2)+1 by omega,
        Nat.cast_succ,Ordinal.add_one_eq_succ]
    refine ⟨⟨_,step,z'.trans v.symm⟩,?_⟩
    rw [step,v,snoc_pairs,Nat.cast_add,← c,← a,← z',e,
      update_count _ _ (by rw [← e]; exact l.trans_le p.1)]
    split <;> simp

theorem shifted_count (n : ℕ) (w : List Bool) :
    phi (shifted.{u} n w) = Dyadic.pairs w := by
  rw [phi,← Word.rank_count]
  have h := (portion n w (word (shifted.{u} n w)) ⟨le_rfl,fun _ _ => rfl⟩).2
  have g : ∀ k, length (shifted.{u} n w) ≤ k → k < (word (shifted n w)).len →
    (word (shifted n w)).plus k = true := fun _ l r => ((not_lt_of_ge l) r).elim
  rw [pending,if_neg (fun f => f.2 g),add_zero] at h
  exact h

theorem displayed_product :
    let x := (9/4 : Surreal.{u})
    let y := (9/8 : Surreal.{u})
    x*y = 81/32 ∧ phi x = 1 ∧ phi y = 1 ∧ phi (x*y) = 2 := by
  dsimp only
  have half : Surreal.powHalf.{u} 1 = 1/2 :=
    (eq_div_iff (by norm_num : (2:Surreal.{u}) ≠ 0)).mpr (by rw [mul_comm];exact start)
  have x : (9/4:Surreal.{u}) = shifted 2 [false] := by norm_num [shifted,value,half]
  have y : (9/8:Surreal.{u}) = shifted 1 [false,false] := by norm_num [shifted,value,half]
  have z : (81/32:Surreal.{u}) = shifted 2 [true,false,false,false] := by
    norm_num [shifted,value,half]
  have p : (9/4:Surreal.{u})*(9/8) = 81/32 := by norm_num
  rw [p,x,y,z,shifted_count,shifted_count,shifted_count]
  norm_num [Dyadic.pairs,rises]

end Dissertation.Phase2.Measures
