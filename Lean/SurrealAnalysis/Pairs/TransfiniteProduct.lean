import SurrealAnalysis.Pairs.Shift
noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B047 Dissertation.B045.Address
open Dissertation.B045.Scale Ordinal Order
open Dissertation.B060 (length length_zero)
variable {e f : Scale.{u}}

theorem short_nat (n : ℕ) (h : short f n) : power f = n := by
  have a : length (power f) = length (n:Surreal.{u}) :=
    ((power_matches f).1.trans h.1).trans (nat_word n).1.symm
  have q (i) : (word (power f)).sym i = (word (n:Surreal.{u})).sym i := by
    rcases lt_or_ge i (n:Ordinal.{u}) with l|l
    · rw [power_sym,h.2 _ l,(nat_word n).2 _ (l.trans_eq (nat_word n).1.symm)]
    rw [symbol,symbol,a,(nat_word n).1,if_neg (not_lt.mpr l),if_neg (not_lt.mpr l)]
  rcases lt_trichotomy (power f) n with l|r|l
  · obtain ⟨i,_,t⟩ := ordered l;exact (t.ne (q i)).elim
  · exact r
  obtain ⟨i,_,t⟩ := ordered l;exact (t.ne (q i).symm).elim

theorem unit_long (h : Long e 1 omega0) : 0 < power e ∧ power e < 1 := by
  have l := h.level.1 0 zero_lt_one
  have v := (h.minus 1 (by rw [h.len];simpa [slot] using
    (slot_inc (1:Ordinal.{u}) omega0_pos))).mpr ⟨0,omega0_pos,by simp [slot]⟩
  constructor
  · apply Address.compare.mp
    exact ⟨0,fun _ t => ((Ordinal.zero_le _).not_lt t).elim,by
      rw [power_sym,l,symbol,length_zero,if_neg (lt_irrefl _)];decide⟩
  apply Address.compare.mp
  refine ⟨1,?_,by rw [power_sym,v,symbol,Dyadic.one_length,if_neg (lt_irrefl _)];decide⟩
  intro i hi
  rw [power_sym,h.level.1 _ hi]
  have c : constant (1:Surreal.{u}) 2 := by simpa using (nat_word.{u} 1).2
  exact (c i (hi.trans_eq Dyadic.one_length.symm)).symm

theorem shift_long (h : Long e 1 omega0) (n : ℕ) (t : short f n) :
    Long (scaleProduct e f) (succ (n:Ordinal.{u})) omega0 := by
  have a := unit_long h
  have eq := (power_add e f).trans (by rw [short_nat n t,add_comm] :
    power e + power f = n + power e)
  have slots (i : Ordinal.{u}) : slot (succ (n:Ordinal.{u})) i = n + slot 1 i := by
    rw [slot,slot,← Ordinal.add_one_eq_succ,add_assoc]
  have len : (scaleProduct e f).exponent.len = n + length (power e) := by
    rw [← (power_matches _).1,eq,shift_length n a.1.le a.2.le]
  refine ⟨isLimit_omega0,by rw [len,slots,(power_matches _).1,h.len],?_⟩
  intro i hi
  rw [← power_sym,eq]
  rw [len] at hi
  rcases lt_or_ge i (n:Ordinal.{u}) with l|l
  · have p := (endpoints n a.1 a.2).1
    have u : i < (word (n:Surreal.{u})).len := l.trans_eq (nat_word n).1.symm
    have g := (nat_word.{u} n).2 i u
    rw [Word.sym,if_pos u,p.2 _ u] at g
    rw [Word.sym,if_pos (u.trans_le p.1),g]
    exact iff_of_false (by decide) (by
      rintro ⟨j,_,rfl⟩;rw [slots] at l;exact (le_add_right _ _).not_lt l)
  have r := (sub_lt_of_le l).mpr hi
  have u := shift_sym n a.1 a.2 r
  rw [Ordinal.add_sub_cancel_of_le l,power_sym] at u
  rw [u,h.minus _ (r.trans_eq (power_matches _).1)]
  apply exists_congr
  intro j
  rw [slots]
  exact and_congr_right fun _ => ⟨fun z => by rw [z,Ordinal.add_sub_cancel_of_le l],
    fun z => by rw [← z,Ordinal.add_sub_cancel]⟩

theorem tower (h : Long e 1 omega0) (m n : ℕ) :
    ∃ y : Surreal.{u}, high y m ∧ constant y 2 ∧ high (e.val*y) (succ (m:Ordinal.{u})) ∧
      Ends (e.val*y) ∧ phi (e.val*y) = omega0 * n ∧ (0 < n → 0 < y) := by
  induction n generalizing m with
  | zero =>
    exact ⟨0,high.zero _,by simp [constant,length_zero],by rw [mul_zero];exact high.zero _,
      by rw [mul_zero];exact Ends.zero,by simp [phi_zero],fun t => (Nat.lt_irrefl _ t).elim⟩
  | succ n ih =>
    obtain ⟨x,u,v,r,s,p,k⟩ := ih (m+1)
    rw [Nat.cast_succ,Ordinal.add_one_eq_succ] at u r
    obtain ⟨f,t⟩ := short_exists (m:Ordinal.{u})
    obtain ⟨b,c⟩ := append u t.level (y := f.val) (.inl rfl)
    obtain ⟨g,j,q⟩ := (shift_long h m t).extend r s
    refine ⟨x+f.val,c,v.append b t (by rw [if_pos (lt_add_of_pos_right x f.pos)]),?_⟩
    rw [mul_add,Nat.cast_succ,Ordinal.add_one_eq_succ,Ordinal.mul_succ,← p]
    refine ⟨g,j,q,fun _ => ?_⟩
    have nn : 0 ≤ x := by
      by_contra! l
      obtain ⟨i,_,a⟩ := ordered l
      rw [symbol 0,length_zero,if_neg (not_lt.mpr (Ordinal.zero_le _))] at a
      rcases lt_or_ge i (length x) with z|z
      · rw [v _ z] at a;omega
      rw [symbol,if_neg (not_lt.mpr z)] at a;exact a.false
    exact add_pos_of_nonneg_of_pos nn f.pos

theorem transfinite (n : ℕ) (hn : 0 < n) :
    ∃ x y : Surreal.{u}, phi x = omega0 ∧ phi y = 1 ∧ phi (x*y) = omega0 * n ∧
      infPart (phi (x*y)) = omega0 * n := by
  obtain ⟨e,h⟩ := long_exists (1:Ordinal.{u}) isLimit_omega0
  obtain ⟨y,_,v,_,_,p,k⟩ := tower h 0 n
  exact ⟨e.val,y,h.single.2.2,phi_constant (k hn) v,p,by
    rw [p,infPart,div_mul_cancel omega0_ne_zero (dvd_mul_right _ _)]⟩
end Dissertation.B046
