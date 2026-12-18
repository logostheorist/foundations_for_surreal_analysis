import SurrealAnalysis.Ordinals.OmegaMap
import SurrealAnalysis.Pairs.Convolution

/-! B052. Actual finite fibers and finite output support. Imported
length estimates appear as hypotheses of the reductions. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B045 Dissertation.B047
open Dissertation.B060 (length leading leading_mono leading_le_self rho rho_neg length_zero)
open scoped NaturalOps

theorem head_principal (a : Ordinal.{u}) : Principal (· ♯ ·) (leading a) := by
  unfold leading
  split
  · exact principal_zero
  · exact principal_natural _

theorem principal_product {a b : Ordinal.{u}}
    (ha : Principal (· ♯ ·) a) (hb : Principal (· ♯ ·) b) :
    Principal (· ♯ ·) (a ⨳ b) := by
  intro x y hx hy
  obtain ⟨p,hp,q,hq,h⟩ := lt_nmul_iff.mp hx
  obtain ⟨r,hr,s,hs,k⟩ := lt_nmul_iff.mp hy
  have t := nadd_le_nadd (le_self_nadd.trans h) (le_self_nadd.trans k)
  rw [nadd_assoc,← nadd_assoc (a ⨳ q),nadd_comm (a ⨳ q),nadd_assoc (r ⨳ b),
      ← nadd_assoc,← nadd_nmul,← nmul_nadd] at t
  exact t.trans_lt (strips ha hb (ha hp hr) (hb hq hs))

theorem principal_fixed {a : Ordinal.{u}} (h : Principal (· ♯ ·) a) : leading a = a := by
  have p : Principal (· + ·) a := fun x y l r => (add_le_nadd x y).trans_lt (h l r)
  rcases principal_add_iff_zero_or_omega0_opow.mp p with rfl|⟨d,rfl⟩
  · exact (leading_zero _).mpr rfl
  · exact leading_power _

theorem head_multiple (a : Ordinal.{u}) : ∃ n : ℕ, a ≤ leading a ⨳ n := by
  by_cases h : a = 0
  · exact ⟨0,h ▸ Ordinal.zero_le _⟩
  have l : a < leading a * omega0 := by
    rw [leading,if_neg h]
    exact (div_lt (opow_pos _ omega0_pos).ne').mp (div_opow_log_lt a one_lt_omega0)
  obtain ⟨k,hk,u⟩ := (lt_mul_of_limit isLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp hk
  exact ⟨n,u.le.trans (mul_le_nmul _ _)⟩

theorem finite_repeat {a b : Ordinal.{u}} (h : a < b)
    (p : Principal (· ♯ ·) b) (n : ℕ) : a ⨳ n < b := by
  induction n with
  | zero => rw [Nat.cast_zero,nmul_zero]; exact (Ordinal.zero_le _).trans_lt h
  | succ n ih => rw [Nat.cast_succ,nmul_add_one]; exact p ih h

theorem leading_product (a b : Ordinal.{u}) :
    leading (a ⨳ b) = leading a ⨳ leading b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨m,hm⟩ := head_multiple a
    obtain ⟨n,hn⟩ := head_multiple b
    have h1 := (nmul_le_nmul_right hm b).trans (nmul_le_nmul_left hn _)
    rw [nmul_assoc,← nmul_assoc (m:Ordinal.{u}),nmul_comm (m:Ordinal.{u}),
      nmul_assoc,← nmul_assoc,← nmul_assoc] at h1
    exact (finite_repeat (finite_repeat h (head_principal _) m)
      (head_principal _) n).not_le ((leading_le_self _).trans h1)
  · have l := leading_mono ((nmul_le_nmul_right (leading_le_self a) (leading b)).trans
      (nmul_le_nmul_left (leading_le_self b) a))
    rwa [principal_fixed (principal_product (head_principal a) (head_principal b))] at l

theorem term_rho (x : Surreal.{u}) (d : Scale.{u}) : rho (Scale.term x d) ≤ rho x := by
  rw [Scale.term,sub_eq_add_neg]
  refine (rho_add _ _).trans (max_le (leading_mono (d.strict.shorter x)) ?_)
  rw [rho_neg]
  exact leading_mono (d.weak.shorter x)

theorem sum_rho {I : Type*} (s : Finset I) (f : I → Surreal.{u}) (T : Ordinal.{u})
    (h : ∀ i ∈ s, rho (f i) ≤ T) : rho (∑ i ∈ s, f i) ≤ T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,rho,length_zero,(leading_zero _).mpr rfl]
    exact Ordinal.zero_le _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (rho_add _ _).trans (max_le (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

open Dissertation.B045.Scale

theorem finite_active {x : Surreal.{u}} (h : nu x < omega0) : (active x).Finite := by
  let f := (supportScan x).before
  obtain ⟨n,hn⟩ := lt_omega0.mp h
  have im : f '' active x ⊆ (fun i : ℕ => (i:Ordinal.{u})) '' Set.Iio n := by
    rintro _ ⟨e,he,rfl⟩
    have u : f e < nu x := (supportScan x).inside e he
    obtain ⟨i,hi⟩ := lt_omega0.mp (u.trans h)
    rw [hi,hn] at u
    exact ⟨i,Nat.cast_lt.mp u,hi.symm⟩
  apply Set.Finite.of_finite_image (((Set.finite_Iio n).image _).subset im)
  intro e he d hd eq
  rcases lt_trichotomy d.val e.val with lt|lt|lt
  · exact False.elim (((supportScan x).step e d he lt).ne eq)
  · exact Scale.ext_val lt.symm
  · exact False.elim (((supportScan x).step d e hd lt).ne eq.symm)

theorem reassemble {x : Surreal.{u}} (h : (active x).Finite) :
    x = ∑ e ∈ h.toFinset, term x e := by
  classical
  apply coeff_injective
  funext d
  change coeff x d = d.coordinate _
  rw [map_sum,Finset.sum_eq_single d]
  · exact (by simpa only [if_true] using (term_coeff x d d).symm)
  · intro e _ ne
    exact (term_coeff x e d).trans (if_neg (fun eq => ne (Scale.ext_val eq)))
  · intro ne
    change coeff (term x d) d = _
    rw [term_coeff,if_pos rfl]
    exact not_ne_iff.mp (fun v => ne (h.mem_toFinset.mpr (d.nonzero_iff.mp v)))

/-- Reconstruct the product term as a sum in the surreal ring. The fiber
may be empty or the sum may cancel, even at an active pair of inputs. -/
theorem collected (x y : Surreal.{u}) (d : Scale.{u}) :
    term (x*y) d = ∑ p ∈ (finite_fiber x y d).toFinset, term x p.1 * term y p.2 := by
  apply coeff_injective
  funext k
  change coeff (term (x*y) d) k = k.coordinate _
  rw [term_coeff,map_sum]
  split
  next eq =>
    rw [← Scale.ext_val eq,convolution]
    apply Finset.sum_congr rfl
    intro p hp
    have h := ((finite_fiber x y d).mem_toFinset.mp hp).2.2
    have u := one_pair h x (term y p.2)
    rw [term_coeff,if_pos rfl] at u
    exact u.symm
  next ne =>
    symm
    apply Finset.sum_eq_zero
    intro p hp
    change coeff _ _ = 0
    by_contra bad
    obtain ⟨a,ha,b,hb,e⟩ := product_support (k.nonzero_iff.mp bad)
    rw [← Scale.nonzero_iff,term_coeff] at ha hb
    have u : p.1.val = a.val := by by_contra v; exact ha (if_neg v)
    have v : p.2.val = b.val := by by_contra w; exact hb (if_neg w)
    have m := ((finite_fiber x y d).mem_toFinset.mp hp).2.2
    rw [u,v,e] at m
    exact ne m.symm

/-- The individual product-length estimate of Proposition 3.6,
specialized to terms of these two inputs. -/
def PairLength (x y : Surreal.{u}) := ∀ e ∈ active x, ∀ f ∈ active y,
  length (term x e * term y f) ≤ length (term x e) ⨳ length (term y f)

theorem collected_bound {x y : Surreal.{u}} (p : PairLength x y) (d : Scale.{u}) :
    rho (term (x*y) d) ≤ rho x ⨳ rho y := by
  rw [collected]
  apply sum_rho
  intro k hk
  have a := (finite_fiber x y d).mem_toFinset.mp hk
  have b := leading_mono (p _ a.1 _ a.2.1)
  rw [leading_product] at b
  exact b.trans ((nmul_le_nmul_right (term_rho x k.1) _).trans
    (nmul_le_nmul_left (term_rho y k.2) _))

theorem finite_output {x y : Surreal.{u}} (p : PairLength x y)
    (fin : nu (x*y) < omega0) : rho (x*y) ≤ rho x ⨳ rho y := by
  conv => lhs; rw [reassemble (finite_active fin)]
  exact sum_rho _ _ _ (fun d _ => collected_bound p d)

theorem weak_output {x y : Surreal.{u}}
    (h : length (x*y) ≤ omega0 ⨳ (length x ⨳ length x) ⨳ (length y ⨳ length y)) :
    rho (x*y) ≤ omega0 ⨳ (rho x ⨳ rho x) ⨳ (rho y ⨳ rho y) := by
  have w : leading omega0.{u} = omega0 := by simpa using leading_power (1:Ordinal.{u})
  simpa only [leading_product,w,rho] using leading_mono h

end Dissertation.SurdReview
