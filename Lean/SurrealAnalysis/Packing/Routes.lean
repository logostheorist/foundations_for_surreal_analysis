import SurrealAnalysis.Packing.Steps
/-! Strengthen B045.CoefficientPath with a count on each dyadic route.
The midpoint and integer prefix constructions follow that file. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y z t : Surreal.{u}} {d : Scale.{u}} {c : O.{u}}

theorem concat (x y z : Surreal.{u}) (c : O.{u}) :
    weight c (span x z) ≤ max (weight c (span x y)) (weight c (span y z)) := by
  apply wmerge
  intro i _ h
  exact (lt_or_ge i (length y)).imp (fun l => ⟨h.1,l⟩) (fun l => ⟨l,h.2⟩)

def Route (d : Scale) (x : Surreal) := d.val ≼ x ∧ ∀ c, weight c (span d.val x) ≤ W d

theorem routeStep (h : Route d x) (g : Solid x y) (n : ℕ) (k : ℤ)
    (a : x = k*d.part n) (b : |y-x| = d.part n) : Route d y :=
  ⟨chain_prefix h.1 g.1,fun c => (concat _ x _ c).trans (max_le (h.2 _) (stepBound g a b _))⟩

theorem nullmass (p : Days) (c : O) (h : ∀ i < c, ¬ p i) : weight c p = 0 := by
  apply (leading_zero _).mpr
  exact (ranked (f := fun _ => 0) (fun i l a => (h _ l a).elim)
    (fun _ _ _ l _ a => (h _ l a).elim)).antisymm (Ordinal.zero_le _)

theorem whole (d : Scale.{u}) (n : ℕ) :
    Solid ((n+1:ℕ)*d.val) ((n+1+1:ℕ)*d.val) := by
    have ih := d.integer_path n
    let a := ((n+1:ℕ):Surreal.{u})*d.val
    have q := increment d (n+1)
    rw [Nat.cast_succ (n+1),add_mul,one_mul] at q ⊢
    have lt : a < a+d.val := lt_add_of_pos_right a d.pos
    refine ⟨q,lt.ne,?_⟩
    intro y l r
    refine ⟨fun _ => ?_,fun k => (lt.asymm k).elim⟩
    by_contra! bad
    have k : (word (y-a)).Prefix (word d.val) := by
      apply reflect_upper (p := a) _ _ d.pos.le (by change a+d.val < y at bad; linarith)
      · rw [_root_.add_sub_cancel]; exact l
      · rw [_root_.add_sub_cancel]; exact r
    have h : Dom y d.val := by
      by_contra g
      have p : 0 < y := by
        change a+d.val < y at bad
        exact (add_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) d.pos) d.pos).trans bad
      have t := nat_prefix (chain_prefix ih.prefix l) p g (n+1+1)
      rw [Nat.cast_succ (n+1),add_mul,one_mul] at t
      exact bad.ne (prefix_unique t ⟨le_rfl,fun _ _ => rfl⟩ (t.1.antisymm r.1))
    have ha : d.weak.mem a := by simpa [a] using d.grid_weak 0 (n+1 : ℕ)
    have u : d.val < y-a := by change a+d.val < y at bad; linarith
    have v := d.simplest (d.pos.trans u) (d.weak.sub h ha)
      (Dom.of_le (by rw [abs_of_pos d.pos,abs_of_pos (d.pos.trans u)]; exact u.le))
    exact u.ne (prefix_unique v ⟨le_rfl,fun _ _ => rfl⟩ (v.1.antisymm k.1))


theorem gridWhole (d : Scale.{u}) (n : ℕ) : Route d ((n+1:ℕ)*d.val) := by
  induction n with
  | zero =>
    simp only [zero_add,Nat.cast_one,one_mul]
    exact ⟨reflP _,fun c => (nullmass _ _ (fun _ _ h => h.2.not_le h.1)).le.trans (Ordinal.zero_le _)⟩
  | succ n ih =>
    refine routeStep ih (whole _ _) 0 (n+1:ℕ) (by simp) ?_
    rw [Nat.cast_succ (n+1),add_mul,one_mul,add_sub_cancel_left,abs_of_pos d.pos,part_zero]

theorem gridMiddle (d : Scale.{u}) (n k : ℕ)
    (l : 0 < k → Route d (k*d.part n))
    (r : Route d ((k+1:ℕ)*d.part n)) :
    Route d (k*d.part n + d.part (n+1)) := by
  let a := (k:Surreal.{u})*d.part n
  let b := ((k+1:ℕ):Surreal.{u})*d.part n
  let c := a+d.part (n+1)
  have db := d.double_part n
  have p := d.part_pos (n+1)
  have eq : b = a+d.part n := by unfold a b; rw [Nat.cast_succ,add_mul,one_mul]
  have g : (word a).Prefix (word c) := by
    have h := d.grid_prefix n k (t := c)
    rw [Int.cast_natCast,show c-(k:Surreal.{u})*d.part n = d.part (n+1) from add_sub_cancel_left _ _,
      abs_of_pos p,show d.part n - d.part (n+1) = d.part (n+1) by linarith] at h
    exact h (by linarith) (d.part_dom _)
  have f : (word b).Prefix (word c) := by
    have h := d.grid_prefix n (k+1 : ℕ) (t := c)
    rw [Int.cast_natCast] at h
    change |c-b| < _ → Dom _ (_ - |c-b|) → (word b).Prefix (word c) at h
    rw [show c-b = -d.part (n+1) by unfold c; linarith,abs_neg,abs_of_pos p,
      show d.part n - d.part (n+1) = d.part (n+1) by linarith] at h
    exact h (by linarith) (d.part_dom _)
  rcases le_total (length a) (length b) with j|j
  · have u : (word (-b)).Prefix (word (-b+d.part (n+1))) := by
      rw [show -b+d.part (n+1) = -c by unfold c; linarith]
      exact reverse_prefix f
    have m : -b+d.part n = -a := by linarith
    have w := solid_half u (by rw [m]; exact reverse_prefix (common_prefix g f j))
      (by rw [m]; exact d.strict.simple_neg (by simpa only [Int.cast_natCast] using d.simple_int n k))
    have v := w.neg
    rw [neg_neg,show -(-b+d.part (n+1)) = c by unfold c; linarith] at v
    exact routeStep r v (n+1) (2*(k+1:ℕ)) (by
      rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_comm 2,mul_assoc,two_mul,double_part])
      (by rw [show c-b = -d.part (n+1) by unfold c; linarith,abs_neg,abs_of_pos p])
  · have nz : 0 < k := by
      by_contra! hn
      have a0 : a = 0 := by simp [a,Nat.eq_zero_of_le_zero hn]
      rw [a0,Dissertation.B060.length_zero] at j
      have t := prefix_unique (common_prefix f g (by change length b ≤ length a; rw [a0,Dissertation.B060.length_zero]; exact j))
        ⟨le_rfl,fun _ _ => rfl⟩ (by rw [a0,Dissertation.B060.length_zero]; exact j.antisymm (Ordinal.zero_le _))
      exact (lt_add_of_pos_right a (d.part_pos n)).ne (t.symm.trans eq)
    have v := solid_half g (by rw [← eq]; exact common_prefix f g j)
      (by rw [← eq]; simpa only [Int.cast_natCast] using d.simple_int n (k+1:ℕ))
    exact routeStep (l nz) v (n+1) (2*(k:ℤ))
      (by rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_comm 2,mul_assoc,two_mul,double_part])
      (by rw [add_sub_cancel_left,abs_of_pos p])

theorem gridPositive (d : Scale.{u}) (n k : ℕ) (h : 0 < k) :
    Route d (k*d.part n) := by
  induction n generalizing k with
  | zero =>
    rw [part_zero]
    cases k with
    | zero => exact (lt_irrefl _ h).elim
    | succ k => exact gridWhole d k
  | succ n ih =>
    have u : ((2 * (k/2):ℕ):Surreal.{u}) * d.part (n+1) =
        ((k/2:ℕ):Surreal.{u})*d.part n := by
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm 2, mul_assoc,two_mul,double_part]
    rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with a|a
    · conv => rhs; lhs; rw [a]
      rw [u]
      exact ih _ (by omega)
    · conv => rhs; lhs; rw [a]
      rw [Nat.cast_succ,add_mul,one_mul,u]
      exact gridMiddle d n (k/2) (ih _) (ih _ (Nat.succ_pos _))


end Dissertation.B052
