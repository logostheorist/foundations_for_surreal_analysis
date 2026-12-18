import SurrealAnalysis.Fields.P2CuestaField
import SurrealAnalysis.Ordinals.OmegaExamples
import SurrealAnalysis.Pairs.PowerAdd

/-! §2.3. Archimedean representatives, leading exponents and comparability. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length length_neg)
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B025 Dissertation.SurdReview Dissertation.CutReview
variable {a b x y : Surreal.{u}}

theorem omega_pos (a : Surreal.{u}) : 0 < omegaMap a := (onto a).choose.pos

theorem omega_add (a b : Surreal.{u}) :
    omegaMap (a+b) = omegaMap a * omegaMap b := by
  obtain ⟨d,rfl⟩ := onto a
  obtain ⟨e,rfl⟩ := onto b
  rw [← power_add,scale_value,scale_value,scale_value]
  rfl

theorem omega_neg (a : Surreal.{u}) : omegaMap (-a) = (omegaMap a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← omega_add,neg_add_cancel,om_zero])

theorem omega_nsmul (a : Surreal.{u}) (n : ℕ) :
    omegaMap (n • a) = omegaMap a ^ n := by
  induction n with
  | zero => rw [zero_smul,om_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,omega_add,ih,pow_succ]

theorem omega_prior_iff : Prior (omegaMap x) (omegaMap y) ↔ Prior x y := by
  refine ⟨fun h => ⟨?_,fun e => h.2 (congrArg omegaMap e)⟩,om_prior⟩
  obtain ⟨d,rfl⟩ := onto x
  obtain ⟨e,rfl⟩ := onto y
  rw [scale_value,scale_value] at h
  exact lift_prefix h.1

theorem omega_prefix (p : Extends x y) : Extends (omegaMap x) (omegaMap y) := by
  by_cases h : x = y
  · subst y
    exact ⟨le_rfl,fun _ _ => rfl⟩
  exact (om_prior ⟨p,h⟩).1

theorem omega_dom : Dom (omegaMap a) (omegaMap b) ↔ a ≤ b := by
  refine ⟨?_,fun h => posDom (omega_pos a).le (om_strict.monotone h)⟩
  obtain ⟨d,rfl⟩ := onto a
  obtain ⟨e,rfl⟩ := onto b
  rw [scale_value,scale_value,power_le]
  exact domScale

def Arch (x y : Surreal.{u}) : Prop := Dom x y ∧ Dom y x

theorem omega_first (p : 0 < x) (h : Arch x (omegaMap a)) : Extends (omegaMap a) x := by
  obtain ⟨d,rfl⟩ := onto a
  rw [scale_value] at *
  apply min_prefix
  rcases le_total d.val x with l|l
  · exact .inl ⟨le_rfl,l,fun t u v => d.first t (d.pos.trans_le u)
      ((posDom (d.pos.trans_le u).le v).trans h.1) (posDom d.pos.le u)⟩
  · exact .inr ⟨l,le_rfl,fun t u v => d.first t (p.trans_le u)
      (posDom (p.trans_le u).le v) (h.2.trans (posDom p.le u))⟩

/-- The default at 0 is unused. In the actual valuation, 0 has value top. -/
def ind (x : Surreal.{u}) : Surreal.{u} := by
  classical
  exact if h : x ≠ 0 then power (Scale.exists_scale h).choose else 0

theorem ind_spec (h : x ≠ 0) : Arch x (omegaMap (ind x)) := by
  rw [ind,dif_pos h,scale_value]
  exact (Scale.exists_scale h).choose_spec

theorem ind_le_iff (h : x ≠ 0) : ind x ≤ a ↔ Dom x (omegaMap a) := by
  rw [← omega_dom]
  exact ⟨(ind_spec h).1.trans, (ind_spec h).2.trans⟩

theorem le_ind_iff (h : x ≠ 0) : a ≤ ind x ↔ Dom (omegaMap a) x := by
  rw [← omega_dom]
  exact ⟨fun t => t.trans (ind_spec h).2,fun t => t.trans (ind_spec h).1⟩

theorem ind_eq_iff (h : x ≠ 0) : ind x = a ↔ Arch x (omegaMap a) := by
  rw [le_antisymm_iff,ind_le_iff h,le_ind_iff h,Arch]

theorem ind_omega (a : Surreal.{u}) : ind (omegaMap a) = a :=
  (ind_eq_iff (omega_pos a).ne').mpr ⟨Dom.refl _,Dom.refl _⟩

theorem ind_one : ind (1 : Surreal.{u}) = 0 := by
  simpa only [om_zero] using ind_omega (0 : Surreal.{u})

theorem ind_surjective : Function.Surjective (ind.{u}) := fun a => ⟨_, ind_omega a⟩

theorem ind_le_ind (hx : x ≠ 0) (hy : y ≠ 0) : ind x ≤ ind y ↔ Dom x y :=
  (ind_le_iff hx).trans ⟨fun h => h.trans (ind_spec hy).2,fun h => h.trans (ind_spec hy).1⟩

theorem ind_mul (hx : x ≠ 0) (hy : y ≠ 0) : ind (x*y) = ind x + ind y := by
  rw [ind_eq_iff (mul_ne_zero hx hy),omega_add]
  exact ⟨times (ind_spec hx).1 (ind_spec hy).1,times (ind_spec hx).2 (ind_spec hy).2⟩

theorem ind_inv (hx : x ≠ 0) : ind x⁻¹ = -ind x := by
  have h := ind_mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx,ind_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem ind_neg (hx : x ≠ 0) : ind (-x) = ind x := by
  rw [ind_eq_iff (neg_ne_zero.mpr hx)]
  simpa only [Arch,Dom,abs_neg] using ind_spec hx

theorem ind_pow (hx : x ≠ 0) (n : ℕ) : ind (x^n) = n • ind x := by
  induction n with
  | zero => rw [pow_zero,ind_one,zero_smul]
  | succ n ih => rw [pow_succ,ind_mul (pow_ne_zero n hx) hx,ih,succ_nsmul]

theorem ind_add (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) :
    ind (x+y) ≤ max (ind x) (ind y) :=
  (ind_le_iff hz).mpr (((ind_le_iff hx).mp (le_max_left _ _)).add
    ((ind_le_iff hy).mp (le_max_right _ _)))

def valuation (x : Surreal.{u}) : WithTop Surreal.{u} :=
  if x = 0 then ⊤ else ↑(-ind x)

theorem valuation_zero : valuation (0 : Surreal.{u}) = ⊤ := if_pos rfl

theorem valuation_one : valuation (1 : Surreal.{u}) = 0 := by
  simp [valuation,ind_one]

theorem valuation_mul (x y : Surreal.{u}) :
    valuation (x*y) = valuation x + valuation y := by
  by_cases h : x = 0
  · simp [h,valuation_zero]
  by_cases k : y = 0
  · simp [k,valuation_zero]
  simp [valuation,h,k,ind_mul h k,neg_add,add_comm]

theorem valuation_add (x y : Surreal.{u}) :
    min (valuation x) (valuation y) ≤ valuation (x+y) := by
  by_cases h : x = 0
  · simp [h,valuation_zero]
  by_cases k : y = 0
  · simp [k,valuation_zero]
  by_cases w : x+y = 0
  · simp [w,valuation_zero]
  rw [valuation,valuation,valuation,if_neg h,if_neg k,if_neg w,
      ← WithTop.coe_min,WithTop.coe_le_coe]
  rcases le_max_iff.mp (ind_add h k w) with l|r
  · exact min_le_of_left_le (neg_le_neg l)
  · exact min_le_of_right_le (neg_le_neg r)

theorem valuation_surjective : Function.Surjective (valuation.{u}) := by
  intro t
  induction t using WithTop.recTopCoe with
  | top => exact ⟨0,valuation_zero⟩
  | coe a => exact ⟨omegaMap (-a),by rw [valuation,if_neg (omega_pos _).ne',ind_omega,neg_neg]⟩

/-- Infinite positive numbers are the right side of the infinity gap. -/
theorem infinite_iff (p : 0 < x) : x ∈ infinityCut.R ↔ 0 < ind x := by
  rw [← not_le,ind_le_iff p.ne',om_zero]
  constructor
  · rintro h ⟨n,l⟩
    rw [abs_of_pos p,abs_one,mul_one] at l
    exact not_le_of_lt (h n) l
  · intro h n
    exact lt_of_not_ge fun b => h ⟨n,by rw [abs_of_pos p,abs_one,mul_one]; exact b⟩

/-- For positive inputs the lower inequality is written without a choice of root. -/
def PowerComparable (x y : Surreal.{u}) := ∃ n : ℕ, 0 < n ∧ y ≤ x^n ∧ x ≤ y^n

theorem root_bound {r : Surreal.{u}} {n : ℕ} (hn : 0 < n)
    (hr : 0 ≤ r) (hy : 0 ≤ y) (he : r^n = x) : x ≤ y^n ↔ r ≤ y := by
  subst x
  exact pow_le_pow_iff_left hr hy hn.ne'

theorem comparable_index (p : 0 < x) (q : 0 < y)
    (hx : x ∈ infinityCut.R) (hy : y ∈ infinityCut.R)
    (h : PowerComparable x y) : Arch (ind x) (ind y) := by
  obtain ⟨n,_,l,r⟩ := h
  have f (a b : Surreal.{u}) (u : 0 < a) (v : 0 < b)
      (s : a ∈ infinityCut.R) (t : b ∈ infinityCut.R) (w : a ≤ b^n) :
      Dom (ind a) (ind b) := by
    have i := (ind_le_ind u.ne' (pow_ne_zero n v.ne')).mpr (posDom u.le w)
    rw [ind_pow v.ne',nsmul_eq_mul] at i
    exact ⟨n,by rwa [abs_of_pos ((infinite_iff u).mp s),abs_of_pos ((infinite_iff v).mp t)]⟩
  exact ⟨f x y p q hx hy r,f y x q p hy hx l⟩

theorem comparable_representative (a : Surreal.{u}) :
    omegaMap (omegaMap a) ∈ infinityCut.R := infinite_value (omega_pos a)

/-- The representative is even a sign prefix of each positive infinite member. -/
theorem comparable_first (q : 0 < y) (hy : y ∈ infinityCut.R)
    (h : PowerComparable (omegaMap (omegaMap a)) y) :
    Extends (omegaMap (omegaMap a)) y := by
  have k := comparable_index (omega_pos _) q (comparable_representative a) hy h
  rw [ind_omega] at k
  have l := omega_prefix (omega_first ((infinite_iff q).mp hy)
      (show Arch (ind y) (omegaMap a) from ⟨k.2,k.1⟩))
  have r := omega_first q (ind_spec q.ne')
  exact ⟨l.1.trans r.1,fun i hi => (l.2 i hi).trans (r.2 i (hi.trans_le l.1))⟩

theorem comparable_minimal (hy : y ∈ infinityCut.R)
    (h : PowerComparable (omegaMap (omegaMap a)) y) :
    length (omegaMap (omegaMap a)) ≤ length y ∧
      (y ≠ omegaMap (omegaMap a) → length (omegaMap (omegaMap a)) < length y) := by
  have q : 0 < y := by simpa using hy 0
  have p := comparable_first q hy h
  exact ⟨p.1,fun l => prior_shorter ⟨p,l.symm⟩⟩

end Dissertation.Phase2.Cuesta
