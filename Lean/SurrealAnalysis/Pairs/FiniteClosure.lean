import SurrealAnalysis.Pairs.Blocks
noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B047 Dissertation.B045.Scale Ordinal Order
open scoped NaturalOps
variable {e : Scale.{u}} {x y : Surreal.{u}}

theorem finite_scale (h : phi x < omega0) (t : e ∈ active x) : phi (power e) < omega0 :=
  (finite_iff _).mpr (le_antisymm ((exponent_bound t).trans_eq ((finite_iff _).mp h))
    (Ordinal.zero_le _))

theorem uniform_fin (h : nu x < omega0)
    (f : ∀ e ∈ active x, phi (power e) < omega0) :
    ∃ D < omega0, ∀ e ∈ active x, phi (power e) < D := by
  let s := supportScan x
  suffices ∀ n : ℕ, ∃ D < omega0, ∀ e ∈ active x, s.before e < n → phi (power e) < D by
    obtain ⟨n,hn⟩ := lt_omega0.mp h
    obtain ⟨D,r,m⟩ := this n
    exact ⟨D,r,fun e a => m e a ((s.inside _ a).trans_eq hn)⟩
  intro n
  induction n with
  | zero =>
    exact ⟨0,omega0_pos,fun _ _ l => ((Ordinal.zero_le _).not_lt
      (by rw [Nat.cast_zero] at l;exact l : s.before _ < 0)).elim⟩
  | succ n ih =>
    obtain ⟨D,l,m⟩ := ih
    by_cases p : (n:Ordinal.{u}) < s.size
    · obtain ⟨a,g,v⟩ := s.full _ p
      refine ⟨max D (succ (phi (power a))),max_lt l (isLimit_omega0.succ_lt (f _ g)),?_⟩
      intro e t r
      rw [Nat.cast_succ,Ordinal.add_one_eq_succ,lt_succ_iff] at r
      rcases r.eq_or_lt with q|q
      · have eq : a = e := Scale.ext_val (le_antisymm
          (le_of_not_gt fun w => (s.step a e g w).ne (v.trans q.symm))
          (le_of_not_gt fun w => (s.step e a t w).ne (q.trans v.symm)))
        rw [eq]
        exact (lt_succ _).trans_le (le_max_right _ _)
      exact (m e t q).trans_le (le_max_left _ _)
    exact ⟨D,l,fun e t _ => m _ t ((s.inside _ t).trans_le (le_of_not_gt p))⟩

theorem finite_normal (h : nu x < omega0)
    (f : ∀ e ∈ active x, phi (power e) < omega0)
    (d : ∀ e, dyadic (coeff x e)) : phi x < omega0 := by
  obtain ⟨D,r,m⟩ := uniform_fin h f
  apply (size_finite _).mp
  refine (block_bound D ?_).trans_lt (principal_mul_omega0 r h)
  rintro e (a|⟨a,n⟩) g
  · exact (off_lt g.2.1).trans (m _ g.1)
  · have z := g.2.2.resolve_right (fun t => t (d e))
    simpa [offset,z] using m e g.2.1

theorem dyadic_product (a : dyadic (coeff x e)) {f : Scale.{u}} (b : dyadic (coeff y f)) :
    dyadic (coeff x e * coeff y f) := by
  obtain ⟨n,k,u⟩ := a
  obtain ⟨m,j,v⟩ := b
  exact ⟨n+m,k*j,by rw [pow_add,mul_mul_mul_comm,u,v,Int.cast_mul]⟩

theorem finiteClosure (hx : phi x < omega0) (hy : phi y < omega0) :
    phi (x*y) < omega0 := by
  apply finite_normal
  · have u := (nu_le_size _).trans_lt ((size_finite _).mpr hx)
    have v := (nu_le_size _).trans_lt ((size_finite _).mpr hy)
    apply (nu_mul x y).trans_lt
    obtain ⟨n,hn⟩ := lt_omega0.mp u
    obtain ⟨m,hm⟩ := lt_omega0.mp v
    rw [hn,hm,nmul_eq_mul,toNatOrdinal_cast_nat,toNatOrdinal_cast_nat,
      ← Nat.cast_mul,NatOrdinal.toOrdinal_cast_nat]
    exact nat_lt_omega0 _
  · intro d hd
    obtain ⟨a,ha,b,hb,q⟩ := product_support hd
    rw [← show scaleProduct a b = d from Scale.ext_val q,power_add,finite_iff]
    have u := Scale.infinite (power a) (power b)
    rw [(finite_iff _).mp (finite_scale hx ha),(finite_iff _).mp (finite_scale hy hb),zero_nadd] at u
    exact u.antisymm (Ordinal.zero_le _)
  · intro d
    rw [convolution]
    generalize (finite_fiber x y d).toFinset = F
    classical
    induction F using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact dyadic_zero
    | @insert p F hp ih =>
      rw [Finset.sum_insert hp]
      exact dyadic_add (dyadic_product (finite_dyadic hx _) (finite_dyadic hy _)) ih
end Dissertation.B046
