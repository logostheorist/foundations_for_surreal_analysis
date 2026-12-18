import SurrealAnalysis.Prefixes.ReducedLengths

/-! Bounds on actual truncations. A proper prefix ends immediately
before the next active scale. All ambient cutoffs are strict. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B045 Dissertation.B045.Scale Dissertation.B047
open Dissertation.B060 (length rho rho_neg leading leading_le_self length_zero)
open scoped NaturalOps

theorem before_eq {x : Surreal.{u}} {e : Scale.{u}} (h : e ∈ active x) :
    takeTerms x ((supportScan x).before e) = e.weak.trunc x := by
  apply coeff_injective
  funext d
  rw [take_coeff,weak_coeff]
  by_cases hd : d ∈ active x
  · have r : (supportScan x).before d < (supportScan x).before e ↔ e.val < d.val :=
      ⟨(supportScan x).ordered _ hd _ h,(supportScan x).step _ _ hd⟩
    rw [if_congr r rfl rfl]
  · simp only [not_ne_iff.mp (mt d.nonzero_iff.mp hd),ite_self]

theorem prefix_bound (x : Surreal.{u}) (D : Ordinal.{u}) :
    (∀ i < nu x, length (takeTerms x i) ≤ D) ↔
    ∀ e ∈ active x, length (e.weak.trunc x) ≤ D := by
  constructor
  · intro h e he
    rw [← before_eq he]
    exact h _ ((supportScan x).inside e he)
  · intro h i hi
    obtain ⟨e,he,rfl⟩ := (supportScan x).full _ hi
    rw [before_eq he]
    exact h e he

theorem limit_length {x : Surreal.{u}} (lim : IsLimit (nu x)) (D : Ordinal.{u}) :
    length x ≤ D ↔ ∀ i < nu x, length (takeTerms x i) ≤ D := by
  rw [prefix_bound]
  refine ⟨fun h e _ => (e.weak.shorter x).trans h,fun h => ?_⟩
  by_contra! l
  obtain ⟨e,he,_⟩ := coverage x l
  obtain ⟨a,ha,r⟩ := (supportScan x).full _ (lim.succ_lt ((supportScan x).inside _ he.active))
  have t := (supportScan x).ordered _ he.active _ ha ((Order.lt_succ _).trans_eq r.symm)
  exact he.2.not_le ((ordered t x).trans (h _ ha))

theorem uniform_iff_sharp {x : Surreal.{u}} {d : Ordinal.{u}}
    (each : ∀ e ∈ active x, rho (term x e) ≤ omega0 ^ d) :
    rho x ≤ omega0 ^ d ↔ ∃ n : ℕ, ∀ i < nu x,
      length (takeTerms x i) ≤ omega0 ^ d * n := by
  constructor
  · intro h
    obtain ⟨a,la,u⟩ := (lt_mul_of_limit isLimit_omega0).mp ((sharp_cutoff x d).mp h)
    obtain ⟨k,rfl⟩ := lt_omega0.mp la
    exact ⟨k,(prefix_bound _ _).mpr (fun e _ => (e.weak.shorter x).trans u.le)⟩
  rintro ⟨n,hn⟩
  have b := (prefix_bound _ _).mp hn
  have lt := Ordinal.mul_lt_mul_of_pos_left (nat_lt_omega0 n) (opow_pos d omega0_pos)
  rcases le_or_gt (length x) (omega0 ^ d * n) with l|l
  · exact (sharp_cutoff _ _).mpr (l.trans_lt lt)
  obtain ⟨e,he,_⟩ := coverage x l
  have eq : e.strict.trunc x = x := by
    by_contra ne
    obtain ⟨a,ha,_,r⟩ := next_scale ne
    exact he.2.not_le ((congrArg length r.symm).trans_le (b a ha))
  have h := (rho_add (head x e) (term x e)).trans
    (max_le ((sharp_cutoff _ d).mpr (he.1.trans_lt lt)) (each _ he.active))
  rwa [finish,eq] at h

theorem uniform_product {x y : Surreal.{u}} (p : PairLength x y)
    {d : Ordinal.{u}} (h : rho x ⨳ rho y = omega0 ^ d) :
    rho (x*y) ≤ rho x ⨳ rho y ↔ ∃ n : ℕ, ∀ i < nu (x*y),
      length (takeTerms (x*y) i) ≤ (rho x ⨳ rho y) * n := by
  rw [h]
  exact uniform_iff_sharp (fun e _ => (collected_bound p e).trans_eq h)

/-- No survival assumption on the pair. Subtract the common rectangle
once. The remaining quadrant is invisible above the product scale. -/
theorem corner (x y : Surreal.{u}) (a b : Scale.{u}) :
    (scaleProduct a b).weak.trunc (x*y) =
      (scaleProduct a b).weak.trunc
        (a.weak.trunc x*y + x*b.weak.trunc y - a.weak.trunc x*b.weak.trunc y) := by
  apply Ball.trunc_eq
  rw [show x*y - (a.weak.trunc x*y + x*b.weak.trunc y - a.weak.trunc x*b.weak.trunc y) =
    (x-a.weak.trunc x)*(y-b.weak.trunc y) by ring]
  exact times (show Dom _ a.val from a.weak.symm (a.weak.close x))
    (show Dom _ b.val from b.weak.symm (b.weak.close y))

def Saves (x : Surreal.{u}) := ∀ a ∈ active x, rho (a.weak.trunc x) < rho x

theorem principal_saves {x : Surreal.{u}} (h : length x = rho x) : Saves x :=
  fun a ha => (leading_le_self _).trans_lt (((grows ha).trans_le
    (a.strict.shorter x)).trans_eq h)

/-- In a minimal failure of the sharp surd bound, at least one active
proper input prefix retains the entire leading monomial. -/
theorem smaller_step {x y : Surreal.{u}} {d : Ordinal.{u}}
    (h : rho x ⨳ rho y = omega0 ^ d) (sx : Saves x) (sy : Saves y)
    (p : PairLength x y)
    (ih : ∀ u v : Surreal.{u}, length u ♯ length v < length x ♯ length y →
      rho (u*v) ≤ rho u ⨳ rho v) : rho (x*y) ≤ rho x ⨳ rho y := by
  apply (uniform_product p h).mpr
  refine ⟨1,(prefix_bound _ _).mpr ?_⟩
  intro e he
  obtain ⟨a,ha,b,hb,r⟩ := product_support he
  have ax := (grows ha).trans_le (a.strict.shorter x)
  have by' := (grows hb).trans_le (b.strict.shorter y)
  have xp := (Ordinal.zero_le _).trans_lt (sx a ha)
  have yp := (Ordinal.zero_le _).trans_lt (sy b hb)
  have s := nmul_lt_nmul_of_pos_right (sx a ha) yp
  have t := nmul_lt_nmul_of_pos_left (sy b hb) xp
  have v := (ih _ _ (nadd_lt_nadd_right ax (length y))).trans_lt s
  have w := (ih _ _ (nadd_lt_nadd_left by' (length x))).trans_lt t
  have j := (ih _ _ (nadd_lt_nadd_of_lt_of_le ax by'.le)).trans_lt
    ((nmul_le_nmul_left (sy b hb).le _).trans_lt s)
  rw [← show scaleProduct a b = e from Scale.ext_val r,corner,Nat.cast_one,mul_one,h]
  apply le_trans (Ball.shorter _ _)
  apply le_of_lt
  apply below_power.mp
  rw [sub_eq_add_neg]
  apply lt_of_le_of_lt (rho_add _ _)
  rw [rho_neg]
  exact max_lt_iff.mpr ⟨(rho_add _ _).trans_lt ((max_lt_iff.mpr ⟨v,w⟩).trans_eq h),j.trans_eq h⟩

/-- One finite support reduces to separate translated rows, even if
the collected output has infinite support. -/
theorem finite_rows {x y : Surreal.{u}} (hx : nu x < omega0)
    (row : ∀ a ∈ active x, rho (term x a * y) ≤ rho (term x a) ⨳ rho y) :
    rho (x*y) ≤ rho x ⨳ rho y := by
  classical
  conv => lhs; rw [reassemble (finite_active hx),Finset.sum_mul]
  apply sum_rho
  intro a ha
  exact (row _ ((finite_active hx).mem_toFinset.mp ha)).trans (nmul_le_nmul_right (term_rho _ _) _)

end Dissertation.SurdReview
