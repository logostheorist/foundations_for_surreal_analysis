import SurrealAnalysis.Runs.Midpoints

/-! Uniform exclusion of earlier birthdays near a dyadic coefficient.
The radius is an actual surreal, so the argument does not identify
infinitesimals with zero. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length length_neg)
variable {x y z a b p r : Surreal.{u}}

def Gap (r x : Surreal.{u}) := ∀ t, |t-x| < r → length x ≤ length t

namespace Gap

theorem zero (r : Surreal.{u}) : Gap r 0 :=
  fun _ _ => by rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _

theorem neg (h : Gap r x) : Gap r (-x) := by
  intro t u
  rw [length_neg,← length_neg t]
  apply h
  rw [sub_neg_eq_add] at u
  rw [show -t-x = -(t+x) by abel,abs_neg]; exact u

theorem mono (h : Gap r x) (g : a ≤ r) : Gap a x :=
  fun _ l => h _ (l.trans_le g)

theorem lower (hx : Gap r x) (hy : Gap r y) (h : Minimal z (x+y) z)
    (l : |z-(x+y)| < r) : z = x+y := by
  rcases h.2.1.eq_or_lt with u|u
  · exact u
  rw [abs_lt] at l
  rcases below_add u h with ⟨v,hv,j,k⟩|⟨v,hv,j,k⟩
  · exact ((not_le_of_gt hv) (hx v (abs_lt.mpr ⟨by linarith,by linarith⟩))).elim
  · exact ((not_le_of_gt hv) (hy v (abs_lt.mpr ⟨by linarith,by linarith⟩))).elim

theorem add (hx : Gap r x) (hy : Gap r y) : Gap r (x+y) := by
  intro t l
  rcases le_total t (x+y) with lt|lt
  · obtain ⟨s,h⟩ := separator lt
    have m : Minimal s (x+y) s := ⟨le_rfl,h.2.1,fun _ a b => h.2.2 _ (h.1.trans a) b⟩
    have lt' : |s-(x+y)| < r := by
      rw [abs_of_nonpos (sub_nonpos.mpr lt)] at l
      rw [abs_of_nonpos (sub_nonpos.mpr h.2.1)]
      linarith only [l,h.1]
    rw [← lower hx hy m lt']
    exact h.2.2 t le_rfl lt
  · obtain ⟨s,h⟩ := separator lt
    have m : Minimal (x+y) s s := ⟨h.1,le_rfl,fun _ a b => h.2.2 _ a (b.trans h.2.1)⟩
    have lt' : |-s - -(x+y)| < r := by
      rw [abs_of_nonneg (sub_nonneg.mpr lt)] at l
      rw [neg_sub_neg,abs_of_nonpos (sub_nonpos.mpr h.1)]
      linarith only [l,h.2.1]
    have u := reverse m
    rw [neg_add] at lt' u
    have eq := lower hx.neg hy.neg u lt'
    rw [← neg_add,neg_inj] at eq
    rw [← eq]
    exact h.2.2 t lt le_rfl

theorem nat (h : Gap r x) (n : ℕ) : Gap r (n*x) := by
  induction n with
  | zero => simpa using zero.{u} r
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ih.add h

theorem int (h : Gap r x) (k : ℤ) : Gap r (k*x) := by
  cases k with
  | ofNat n => simpa using h.nat n
  | negSucc n => simpa [Int.cast_negSucc,add_mul] using (h.nat (n+1)).neg

theorem to_prefix (g : Gap r x) (h : |y-x| < r) : (word x).Prefix (word y) := by
  rw [abs_lt] at h
  apply min_prefix
  rcases le_total x y with l|l
  · exact .inl ⟨le_rfl,l,fun t u v => g t (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩
  · exact .inr ⟨l,le_rfl,fun t u v => g t (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩

theorem translate (g : Gap r p) (h : Minimal x y y) (l : y-x < r) :
    (word (p+y)).Prefix (word (p+x)) := by
  obtain ⟨t,u⟩ := separator (add_le_add_left h.1 p)
  suffices t = p+y by
    rw [← this]
    exact min_prefix (.inr ⟨u.1,le_rfl,fun _ a b => u.2.2 _ a (b.trans u.2.1)⟩)
  rcases u.2.1.eq_or_lt with e|e
  · exact e
  have m : Minimal t (p+y) t := ⟨le_rfl,u.2.1,fun _ a b => u.2.2 _ (u.1.trans a) b⟩
  rcases below_add e m with ⟨v,hv,j,k⟩|⟨v,hv,j,k⟩
  · have R : r ≤ p-v := le_of_not_gt fun z =>
      (not_le_of_gt hv) (g v (by rw [abs_of_neg (sub_neg.mpr j)]; linarith))
    linarith only [k,u.1,l,R]
  · exact ((not_le_of_gt hv) (h.2.2 v (le_of_add_le_add_left (u.1.trans k)) j.le)).elim

end Gap

namespace Scale
variable {d : Scale.{u}}
theorem gap_part (h : (word d.val).Prefix (word x)) (p : 0 < x)
    (small : d.strict.mem x) (n : ℕ) : Gap (d.part n - x) (d.part n) := by
  intro t ht
  rw [abs_lt] at ht
  exact (part_interval h p small n).2.2 _ (by linarith) (by linarith)

theorem gap_head (x : Surreal.{u}) (d : Scale.{u}) (h : Dom r d.val) : Gap r (head x d) := by
  intro t l
  apply d.weak.simple x
  exact (Dom.of_le (l.le.trans (le_abs_self _))).trans h

end Scale
end Dissertation.B045
