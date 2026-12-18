import SurrealAnalysis.Runs.Subdivision

/-! A path from the unit monomial to a dyadic multiple consists of
finitely many monochromatic intervals, each nonempty. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length)
variable {a b c y : Surreal.{u}}

def Solid (a b : Surreal.{u}) :=
  (word a).Prefix (word b) ∧ a ≠ b ∧
    ∀ y, (word a).Prefix (word y) → (word y).Prefix (word b) →
      (a < b → y ≤ b) ∧ (b < a → b ≤ y)

inductive Path (a : Surreal.{u}) : Surreal.{u} → Prop
  | initial : Path a a
  | step {b c} : Path a b → Solid b c → Path a c

theorem Solid.neg (g : Solid a b) : Solid (-a) (-b) := by
  refine ⟨reverse_prefix g.1,mt neg_inj.mp g.2.1,?_⟩
  intro t u v
  have l := reverse_prefix u
  have r := reverse_prefix v
  rw [neg_neg] at l r
  obtain ⟨p,q⟩ := g.2.2 _ l r
  constructor
  · intro h
    linarith only [q (neg_lt_neg_iff.mp h)]
  · intro h
    linarith only [p (neg_lt_neg_iff.mp h)]

theorem Path.neg (p : Path a b) : Path (-a) (-b) := by
  induction p with
  | initial => exact .initial
  | step _ w ih => exact .step ih w.neg

theorem Path.prefix (p : Path a b) : (word a).Prefix (word b) := by
  induction p with
  | initial => exact ⟨le_rfl,fun _ _ => rfl⟩
  | step _ w ih => exact chain_prefix ih w.1

namespace Scale
variable {d : Scale.{u}} {n : ℕ}

theorem increment (d : Scale.{u}) (n : ℕ) :
    (word (n*d.val)).Prefix (word ((n+1:ℕ)*d.val)) := by
  induction n with
  | zero =>
    simp only [zero_add,Nat.cast_zero,zero_mul,Nat.cast_one,one_mul]
    exact min_prefix (.inl ⟨le_rfl,d.pos.le,fun _ _ _ => by
      rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _⟩)
  | succ n ih =>
    let v := (n:Surreal.{u})*d.val
    have p := d.pos
    simp only [Nat.cast_succ,add_mul,one_mul] at ih ⊢
    obtain ⟨z,u,w,r⟩ := separator (show v+d.val ≤ v+d.val+d.val by linarith)
    have eq : v+d.val = z := by
      rcases u.eq_or_lt with h|h
      · exact h
      rcases above_add h ⟨u,le_rfl,fun _ l t => r _ l (t.trans w)⟩ with
        ⟨s,a,b,c⟩|⟨s,a,b,c⟩
      · exact ((not_le_of_gt a) ((min_left ih (lt_add_of_pos_right _ p).le).2.2 _
          b.le (by change s ≤ v+d.val; linarith only [c,w]))).elim
      · have q := p.trans b
        exact ((not_le_of_gt a) (d.first s q ⟨2,by
          rw [abs_of_pos p,abs_of_pos q,Nat.cast_ofNat,two_mul]; linarith only [c,w]⟩
          (Dom.of_le (by rw [abs_of_pos p,abs_of_pos q]; exact b.le)))).elim
    exact min_prefix (.inl ⟨le_rfl,by linarith,fun _ l t =>
      (congrArg length eq).le.trans (r _ l t)⟩)

theorem integer_path (d : Scale.{u}) (n : ℕ) : Path d.val ((n+1:ℕ)*d.val) := by
  induction n with
  | zero => simpa using (Path.initial (a := d.val))
  | succ n ih =>
    let a := ((n+1:ℕ):Surreal.{u})*d.val
    have q := increment d (n+1)
    rw [Nat.cast_succ (n+1),add_mul,one_mul] at q ⊢
    have lt : a < a+d.val := lt_add_of_pos_right a d.pos
    refine Path.step ih ⟨q,lt.ne,?_⟩
    intro y l r
    refine ⟨fun _ => ?_,fun k => (lt.asymm k).elim⟩
    by_contra! bad
    have k : (word (y-a)).Prefix (word d.val) := by
      apply reflect_upper (p := a) _ _ d.pos.le (by change a+d.val < y at bad; linarith)
      · rw [add_sub_cancel]; exact l
      · rw [add_sub_cancel]; exact r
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

theorem solid_half (u : (word a).Prefix (word (a+d.part (n+1))))
    (b : (word (a+d.part n)).Prefix (word a))
    (s : d.strict.Simple (a+d.part n)) : Solid a (a+d.part (n+1)) := by
  have l := lt_add_of_pos_right a (d.part_pos (n+1))
  exact ⟨u,l.ne,fun _ h g => ⟨fun _ => no_overshoot h g b s,fun r => (l.asymm r).elim⟩⟩

theorem middle (d : Scale.{u}) (n k : ℕ)
    (l : 0 < k → Path d.val (k*d.part n))
    (r : Path d.val ((k+1:ℕ)*d.part n)) :
    Path d.val (k*d.part n + d.part (n+1)) := by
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
    exact Path.step r v
  · have nz : 0 < k := by
      by_contra! hn
      have a0 : a = 0 := by simp [a,Nat.eq_zero_of_le_zero hn]
      rw [a0,Dissertation.B060.length_zero] at j
      have t := prefix_unique (common_prefix f g (by change length b ≤ length a; rw [a0,Dissertation.B060.length_zero]; exact j))
        ⟨le_rfl,fun _ _ => rfl⟩ (by rw [a0,Dissertation.B060.length_zero]; exact j.antisymm (Ordinal.zero_le _))
      exact (lt_add_of_pos_right a (d.part_pos n)).ne (t.symm.trans eq)
    exact Path.step (l nz) (solid_half g (by rw [← eq]; exact common_prefix f g j)
      (by rw [← eq]; simpa only [Int.cast_natCast] using d.simple_int n (k+1:ℕ)))

theorem positive_path (d : Scale.{u}) (n k : ℕ) (h : 0 < k) :
    Path d.val (k*d.part n) := by
  induction n generalizing k with
  | zero =>
    rw [part_zero]
    cases k with
    | zero => exact (lt_irrefl _ h).elim
    | succ k => exact d.integer_path k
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
      exact d.middle n (k/2) (ih _) (ih _ (Nat.succ_pos _))

end Scale
end Dissertation.B045
