import SurrealAnalysis.NormalForms.P2CuestaReal

/-! §2.3. Purely infinite numbers, infinitesimals, and omnific integers. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff term active)
variable {x y j u : Surreal.{u}} {r : ℝ}

def PurelyInfinite (x : Surreal.{u}) :=
  ∀ m ∈ support x, ∃ a : Surreal.{u}, 0 < a ∧ m = omegaMap a

theorem pure_iff : PurelyInfinite x ↔ ∀ e ∈ active x, 1 < e.val := by
  constructor
  · intro h e he
    obtain ⟨a,ha,t⟩ := h _ ((mem_support e).mpr (e.nonzero_iff.mpr he))
    exact om_zero.symm.trans_lt ((om_strict ha).trans_eq t.symm)
  · rintro h _ ⟨⟨e,he⟩,rfl⟩
    exact ⟨power e,om_strict.lt_iff_lt.mp (by rw [om_zero,scale_value]; exact h e he),
        (scale_value e).symm⟩

theorem pure_iff_trunc : PurelyInfinite x ↔ unitScale.weak.trunc x = x := by
  rw [pure_iff]
  constructor
  · intro h
    apply Scale.coeff_injective
    funext e
    rw [Scale.weak_coeff,unit_val]
    split
    · rfl
    next t => exact (not_ne_iff.mp fun ne => t (h e (e.nonzero_iff.mp ne))).symm
  · intro h e he
    by_contra t
    have eq := Scale.weak_coeff x unitScale e
    rw [h,unit_val,if_neg t] at eq
    exact e.nonzero_iff.mpr he eq

theorem pure_zero_mem : PurelyInfinite (0 : Surreal.{u}) :=
  pure_iff_trunc.mpr (unitScale.weak.trunc_zero unitScale.weak.zero)

theorem pure_one_not_mem : ¬ PurelyInfinite (1 : Surreal.{u}) := by
  intro h
  have p := pure_iff_trunc.mp h
  rw [unitScale.weak.trunc_zero (show Dom (1 : Surreal.{u}) unitScale.val by rw [unit_val]; exact Dom.refl _)] at p
  exact zero_ne_one p

theorem pure_add_mem (hx : PurelyInfinite x) (hy : PurelyInfinite y) :
    PurelyInfinite (x+y) := by
  rw [pure_iff_trunc,Ball.trunc_add,pure_iff_trunc.mp hx,pure_iff_trunc.mp hy]

theorem pure_neg_mem (hx : PurelyInfinite x) : PurelyInfinite (-x) := by
  have h := unitScale.weak.trunc_add x (-x)
  rw [add_neg_cancel,unitScale.weak.trunc_zero unitScale.weak.zero,pure_iff_trunc.mp hx] at h
  exact pure_iff_trunc.mpr (eq_neg_of_add_eq_zero_right h.symm)

theorem pure_mul_mem (hx : PurelyInfinite x) (hy : PurelyInfinite y) :
    PurelyInfinite (x*y) := by
  apply pure_iff.mpr
  intro e he
  obtain ⟨a,ha,b,hb,t⟩ := product_support he
  rw [← t]
  exact one_lt_mul_of_lt_of_le (pure_iff.mp hx a ha) (pure_iff.mp hy b hb).le

theorem pure_omega (h : 0 < x) : PurelyInfinite (omegaMap x) := by
  obtain ⟨e,rfl⟩ := onto x
  rw [scale_value,pure_iff]
  intro d hd
  have v := d.nonzero_iff.mpr hd
  rw [coeff_of_scale] at v
  have eq : e.val = d.val := by_contra fun k => v (if_neg k)
  rw [← eq,← scale_value,← om_zero]
  exact om_strict h

theorem infinite_not_pure :
    omegaMap (1 : Surreal.{u}) + 1 ∈ infinityCut.R ∧ ¬PurelyInfinite (omegaMap (1 : Surreal.{u}) + 1) := by
  refine ⟨fun n => (infinite_value zero_lt_one n).trans (lt_add_one _),fun h => ?_⟩
  exact pure_one_not_mem (by simpa using pure_add_mem (pure_neg_mem (pure_omega zero_lt_one)) h)

def Infinitesimal (x : Surreal.{u}) := unitScale.strict.mem x

theorem infinitesimal_iff : Infinitesimal x ↔ ∀ n : ℕ, n * |x| < 1 := by
  change (¬ Dom unitScale.val x) ↔ _
  simp [Dom,unit_val]

theorem infinitesimal_add (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x+y) := unitScale.strict.add hx hy

theorem infinitesimal_neg (hx : Infinitesimal x) : Infinitesimal (-x) :=
  unitScale.strict.neg hx

theorem real_trunc (r : ℝ) : unitScale.strict.trunc (real r) = real.{u} r :=
  unitScale.strict.same (by
    change unitScale.strict.Simple (NormalForm.pure unitScale r)
    exact pure_term unitScale r ▸ Scale.pure (NormalForm.pure unitScale r) unitScale)

theorem real_weak (r : ℝ) : unitScale.weak.trunc (real r) = (0 : Surreal.{u}) :=
  unitScale.weak.trunc_zero (pure_dom unitScale r)

theorem decomposition (x : Surreal.{u}) :
    PurelyInfinite (unitScale.weak.trunc x) ∧
    Infinitesimal (x - unitScale.strict.trunc x) ∧
    x = unitScale.weak.trunc x + real (coeff x unitScale) + (x - unitScale.strict.trunc x) := by
  refine ⟨pure_iff_trunc.mpr (unitScale.weak.same (unitScale.weak.simple _)),
    unitScale.strict.symm (unitScale.strict.close x),?_⟩
  have h := Scale.finish x unitScale
  rw [term_eq,unit_val,one_mul,Scale.head] at h
  rw [h,add_sub_cancel]

theorem decomposition_unique (hj : PurelyInfinite j) (hu : Infinitesimal u)
    (h : x = j + real r + u) :
    j = unitScale.weak.trunc x ∧ r = coeff x unitScale ∧ u = x - unitScale.strict.trunc x := by
  have h0 : unitScale.weak.trunc u = 0 := unitScale.weak.trunc_zero (unitScale.incl _ hu)
  have h1 : unitScale.strict.trunc u = 0 := unitScale.strict.trunc_zero hu
  have hj0 := pure_iff_trunc.mp hj
  have hj1 : unitScale.strict.trunc j = j := by
    rw [← hj0,Ball.refine_cut (fun a h => unitScale.incl a h)]
  have hj2 : unitScale.weak.trunc x = j := by
    rw [h,Ball.trunc_add,Ball.trunc_add,h0,hj0,real_weak,add_zero,add_zero]
  have hs : unitScale.strict.trunc x = j + real r := by
    rw [h,Ball.trunc_add,Ball.trunc_add,h1,hj1,real_trunc,add_zero]
  have hr := Scale.finish x unitScale
  rw [Scale.head,term_eq,unit_val,one_mul,hj2,hs] at hr
  exact ⟨hj2.symm,real_strict.injective (add_left_cancel hr).symm,by rw [hs,h,add_sub_cancel_left]⟩

def Omnific (x : Surreal.{u}) := Presents ⟨{x-1},{x+1}⟩ x

theorem omnific_iff : Omnific x ↔ Gap 1 x := by
  have b (t : Surreal.{u}) : Between ⟨{x-1},{x+1}⟩ t ↔ |t-x| < 1 := by
    simp only [Between,Set.mem_singleton_iff,forall_eq,abs_lt]
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
  exact ⟨fun h t u => h.2 t ((b t).mpr u),
    fun h => ⟨(b x).mpr (by simp),fun t u => h t ((b t).mp u)⟩⟩

theorem one_gap : Gap (1 : Surreal.{u}) 1 := by
  intro z h
  exact first_positive.2 z ⟨fun t he => (show t = 0 from he).trans_lt
    (by linarith [abs_lt.mp h]),fun _ he => False.elim he⟩

theorem integer_sum (hj : PurelyInfinite j) (k : ℤ) : Omnific (j+k) := by
  have t : Gap 1 j := by
    have v := Scale.gap_head j unitScale
      (show Dom 1 unitScale.val by rw [unit_val]; exact Dom.refl _)
    rwa [Scale.head,pure_iff_trunc.mp hj] at v
  exact omnific_iff.mpr (t.add (by simpa using one_gap.int k))

theorem near_omnific (x : Surreal.{u}) :
    ∃ k : ℤ, |x-(unitScale.weak.trunc x+k)| < 1 := by
  let r := coeff x unitScale
  let k := ⌊r+1/2⌋
  have l : r < (k:ℝ)+1/2 := by
    have h : r+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  have b : (k:ℝ) ≤ r+1/2 := Int.floor_le _
  have p := real_strict.{u} l
  have q := real_strict.{u}.monotone b
  rw [map_add,map_intCast,real_half] at p
  rw [map_add,map_intCast,real_half] at q
  have v := (infinitesimal_iff.mp (decomposition x).2.1) 2
  rw [Nat.cast_ofNat,← lt_div_iff₀' (by norm_num : (0 : Surreal.{u}) < 2),abs_lt] at v
  refine ⟨k,abs_lt.mpr ?_⟩
  have h : x = unitScale.weak.trunc x + real r + (x-unitScale.strict.trunc x) :=
    (decomposition x).2.2
  constructor <;> linarith

theorem omnific_decomposition :
    Omnific x ↔ ∃ j : Surreal.{u}, PurelyInfinite j ∧ ∃ k : ℤ, x = j+k := by
  constructor
  · intro h
    obtain ⟨k,u⟩ := near_omnific x
    let j := unitScale.weak.trunc x
    have hj : PurelyInfinite j := (decomposition x).1
    refine ⟨j,hj,k,?_⟩
    have l := (omnific_iff.mp h).to_prefix (by rw [abs_sub_comm]; exact u)
    have r := (omnific_iff.mp (integer_sum hj k)).to_prefix u
    by_contra ne
    exact (prior_shorter ⟨l,ne⟩).not_le r.1
  · rintro ⟨j,hj,k,rfl⟩
    exact integer_sum hj k

theorem omnific_unique (hj : PurelyInfinite j) (k : ℤ) (h : x = j + k) :
    j = unitScale.weak.trunc x ∧ (k : ℝ) = coeff x unitScale := by
  have v := decomposition_unique (x := x) (r := k) hj
    (show Infinitesimal 0 from unitScale.strict.zero) (by rw [map_intCast,add_zero,h])
  exact ⟨v.1,v.2.1⟩

end Dissertation.Phase2.Cuesta
