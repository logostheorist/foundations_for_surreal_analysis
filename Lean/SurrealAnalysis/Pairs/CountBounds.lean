import SurrealAnalysis.Pairs.Convolution
import SurrealAnalysis.Pairs.Long

noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B047 Dissertation.B045.Address
open Dissertation.B045.Scale Ordinal Order
open scoped NaturalOps
variable {e d f : Scale.{u}} {x y : Surreal.{u}} {i : Ordinal.{u}}

theorem embed {a b : Ordinal.{u}} (p : Ordinal.{u} → Ordinal.{u} → Prop)
    (total : ∀ i < a, ∃ j < b, p i j)
    (inc : ∀ i j k l, p i k → p j l → i < j → k < l) : a ≤ b := by
  have h : ∀ i < a, ∀ j, p i j → i ≤ j := by
    intro i
    induction i using Ordinal.induction with
    | h i ih =>
      intro hi j v
      apply le_of_not_gt
      intro l
      obtain ⟨k,_,t⟩ := total j (l.trans hi)
      exact (ih j l (l.trans hi) k t).not_lt (inc _ _ _ _ t v l)
  by_contra! l
  obtain ⟨j,hj,t⟩ := total b l
  exact hj.not_le (h b l j t)

def w (e : Scale.{u}) := word (power e)
theorem wlen (e : Scale.{u}) : (w e).len = e.exponent.len := power_matches e |>.1

theorem minus_marker (l : i < (w e).len) :
    Down e i ↔ (w e).marker i ∧ (w e).plus i = false := by
  have sym (j) (h : j < (w e).len) :
      e.exponent.sym j = if (w e).plus j then 2 else 0 := by
    rw [← power_sym]; exact if_pos h
  rw [Down,sym _ l]
  constructor
  · rintro ⟨u,v⟩
    have a : (w e).plus i = false := by split at u <;> simp_all
    refine ⟨⟨?_,.inl a⟩,a⟩
    intro j hj
    obtain ⟨k,b,c,t⟩ := v _ hj
    rw [sym k (c.trans l)] at t
    refine ⟨k,b,c,?_⟩
    rw [a]; split at t <;> simp_all
  rintro ⟨⟨u,_⟩,v⟩
  refine ⟨by simp [v],?_⟩
  intro j hj
  obtain ⟨k,b,c,t⟩ := u _ hj
  rw [v] at t
  exact ⟨k,b,c,by rw [sym k (c.trans l)];simp_all⟩

theorem marker_before (a : (w e).marker i) {j} (b : (w e).marker j)
    (l : i < j) (r : j < (w e).len) : Down e i := by
  refine (minus_marker (l.trans r)).mpr ⟨a,a.2.resolve_right ?_⟩
  intro g
  obtain ⟨k,s,t,h⟩ := b.1 _ l
  exact h ((g k s (t.trans r)).trans (g j l.le r).symm)

theorem start_mem (h : e ∈ active x) (t : d ∈ pref e) :
    Key.start d ∈ keys pref (supp dyadic (coeff x)) :=
  ⟨e,e.nonzero_iff.mpr h,t⟩

theorem exponent_bound (h : e ∈ active x) :
    infPart (phi (power e)) ≤ infPart (phi x) := by
  rw [← count_eq x,cut]
  let v := w e
  let r := v.atPos v.marker
  let s := scan x
  have atM : ∀ j < phi (power e), r j < v.len ∧ v.marker (r j) := by
    intro j hj
    have q := (v.rank_iff _ _ _).mp (show j < v.rank v.marker v.len from
      by rw [Word.rank_count];exact hj)
    exact ⟨q,v.member _ _ q⟩
  suffices phi (power e) ≤ succ (size x) from this.trans_lt (by
    rw [← Ordinal.add_one_eq_succ];exact add_lt_add_left one_lt_omega0 _)
  let P := fun i j : Ordinal.{u} => i < phi (power e) ∧
    ((∃ d ∈ pref e, d.exponent.len = r i ∧ j = s.before (.start d)) ∨
      (¬Down e (r i)) ∧ j = size x)
  apply embed P
  · intro i hi
    by_cases a : Down e (r i)
    · obtain ⟨d,b,_⟩ := e.has_branch a.lt
      have p : d ∈ pref e := by
        change d.exponent.branch e.exponent d.exponent.len ∧ Down e d.exponent.len
        rw [b.1]; exact ⟨b,a⟩
      exact ⟨_,(s.inside _ (start_mem h p)).trans (lt_succ _),hi,.inl ⟨d,p,b.1,rfl⟩⟩
    exact ⟨_,lt_succ _,hi,.inr ⟨a,rfl⟩⟩
  · rintro i j k l ⟨hi,t⟩ ⟨hj,u⟩ ij
    have a := v.increasing v.marker ij
    obtain ⟨d,p,b,rfl⟩ := t.resolve_right fun g =>
      g.1 (marker_before (atM _ hi).2 (atM _ hj).2 a (atM _ hj).1)
    rcases u with ⟨f,q,c,rfl⟩|⟨_,rfl⟩
    · exact s.step _ _ (start_mem h p) (.inl (nested_down p q (by simp only [level]; rw [b,c]; exact a)))
    · exact s.inside _ (start_mem h p)

theorem finite_iff (a : Ordinal.{u}) : a < omega0 ↔ infPart a = 0 := by
  simpa [infPart] using (cut a 0).symm

theorem size_finite (x : Surreal.{u}) : size x < omega0 ↔ phi x < omega0 := by
  rw [finite_iff,finite_iff,count_eq]

theorem finite_dyadic (h : phi x < omega0) (e : Scale.{u}) : dyadic (coeff x e) := by
  by_contra nd
  have he : coeff x e ≠ 0 := fun t => nd (t.symm ▸ dyadic_zero)
  let s := scan x
  have t : ∀ n : ℕ, (n:Ordinal.{u}) ≤ s.before (.term e n) := by
    intro n
    induction n with
    | zero => exact Ordinal.zero_le _
    | succ n ih =>
      rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
      exact succ_le_of_lt (ih.trans_lt (s.step _ _ ⟨he,.inr nd⟩
        (.inr ⟨rfl,by change (n:Ordinal.{u}) < ↑(n+1); exact_mod_cast Nat.lt_succ_self n⟩)))
  obtain ⟨n,hn⟩ := lt_omega0.mp ((size_finite x).mpr h)
  exact (t n).not_lt ((s.inside (.term e n) ⟨he,.inr nd⟩).trans_eq hn)
end Dissertation.B046
