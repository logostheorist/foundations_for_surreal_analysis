import SurrealAnalysis.Prefixes.P2ScaleRemainder

/-! Refine B052.Steps and B052.Routes to compute each dyadic increment.
The embeddings and midpoint argument are taken from those proofs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}

theorem stepMass (h : Solid x z) {n : ℕ} {k : ℤ} (ex : x = k*d.part n)
    (ez : |z-x| = d.part n) (c : O) : mass c (span x z) ≤ mass (length d.val) (low d) := by
  suffices aux : ∀ a b : Surreal.{u}, Solid a b → a < b → ∀ k : ℤ, a = k*d.part n →
      b-a = d.part n → mass c (span a b) ≤ mass (length d.val) (low d) by
    rcases lt_or_gt_of_ne h.2.1 with l|l
    · rw [abs_of_pos (sub_pos.mpr l)] at ez
      exact aux _ _ h l k ex ez
    rw [← negspan]
    exact aux _ _ h.neg (neg_lt_neg l) (-k) (by rw [Int.cast_neg,neg_mul,← ex])
      (by rw [neg_sub_neg,← ez,abs_of_neg (sub_neg.mpr l),neg_sub])
  intro a b s l m e r
  apply embed (fun i j => ∃ t, t ≼ b ∧ t < b ∧ Slot d (t-a) ∧ length t = i ∧ length (t-a) = j)
  · intro i _ hi
    obtain ⟨t,et,p⟩ := day _ hi.2.le
    have u := common_prefix s.1 p (hi.1.trans_eq et.symm)
    have w := (s.2.2 t u p).1 l
    have tb := w.lt_of_ne fun eq => hi.2.ne (et.symm.trans (congrArg length eq))
    have at' : a ≤ t := le_of_not_gt fun q => l.asymm (prefix_gt u p q)
    have a' := slotBack p at' tb e r
    exact ⟨_,shorter a'.1 a'.2.ne,⟨_,a',rfl⟩,t,p,tb,a',et,rfl⟩
  rintro _ _ _ _ lt ⟨t,u,v,w,rfl,rfl⟩ ⟨t',u',v',w',rfl,rfl⟩
  exact (lowerDay w.1 w'.1 w.2 w'.2).mpr (sub_lt_sub_right ((lowerDay u u' v v').mp lt) _)

theorem stepExact (h : Solid x y) (n : ℕ) (k : ℤ) (ex : x = k*d.part n)
    (eq : |y-x| = d.part n) : length y = length x + W d := by
  apply le_antisymm
  · have m := stepMass h ex eq (length y)
    rw [low_mass] at m
    exact (interval_mass h.1).symm.trans_le (add_le_add_left m _)
  apply cost_le h.1
  · obtain ⟨m,v⟩ := d.part_dom n
    exact ⟨m,by rwa [eq,← abs_of_pos (d.part_pos n)]⟩
  obtain ⟨m,v⟩ := d.small_part n
  rw [abs_of_pos (d.part_pos _)] at v
  exact ⟨m,by rwa [eq]⟩

theorem midpoint (d : Scale.{u}) (n k : ℕ) :
    length (k*d.part n + d.part (n+1)) =
    max (length (k*d.part n)) (length ((k+1:ℕ)*d.part n)) + W d := by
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
    rw [max_eq_right j]
    exact stepExact v (n+1) (2*(k+1:ℕ)) (by
      rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_comm 2,mul_assoc,two_mul,double_part])
      (by rw [show c-b = -d.part (n+1) by unfold c; linarith,abs_neg,abs_of_pos p])
  · have v := solid_half g (by rw [← eq]; exact common_prefix f g j)
      (by rw [← eq]; simpa only [Int.cast_natCast] using d.simple_int n (k+1:ℕ))
    rw [max_eq_left j]
    exact stepExact v (n+1) (2*(k:ℤ))
      (by rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_comm 2,mul_assoc,two_mul,double_part])
      (by rw [add_sub_cancel_left,abs_of_pos p])



theorem natural_increment {x : Ordinal.{u}} (h : W d ∣ x) :
    x ♯ W d = x + W d := by
  have p := (wpos d).ne'
  refine le_antisymm ((block_bound p (head_principal _) _ _).trans ?_) (add_le_nadd _ _)
  rw [block,Ordinal.div_self p,nadd_one,Ordinal.mod_eq_zero_of_dvd h,
    Ordinal.mod_eq_zero_of_dvd (dvd_refl _),nadd_zero,add_zero,Ordinal.mul_succ,Ordinal.div_mul_cancel p h]

end Dissertation.Phase2.PureLengths
