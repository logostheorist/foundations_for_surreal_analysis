import SurrealAnalysis.Limits.GapLimits
import SurrealAnalysis.Ordinals.OmegaMap

/-! Omega examples on the same universe-relative surreal quotient as the cuts. -/
noncomputable section
universe u
namespace Dissertation.CutReview
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B060 (length length_zero length_ordinal le_length)
open Dissertation.B025 Dissertation.SurdReview
open Ordinal

theorem om_strict : StrictMono omegaMap.{u} := by
  intro x y l
  obtain ⟨d,rfl⟩ := onto x
  obtain ⟨e,rfl⟩ := onto y
  rwa [scale_value,scale_value,← power_lt]

theorem om_zero : omegaMap (0 : Surreal.{u}) = 1 := by
  let S : Sides.{u} := ⟨{0},∅⟩
  have low (y : Surreal.{u}) (p : 0 < y) : 1 ≤ length y := by
    rw [← Ordinal.succ_zero]
    apply Order.succ_le_iff.mpr
    apply toSurreal.lt_iff_lt.mp
    rw [Dissertation.B049.emb_zero]
    exact p.trans_le (le_length y)
  have first (y : Surreal.{u}) (p : 0 < y) (w : length y ≤ 1) : Presents S y :=
    ⟨⟨fun _ h => (show _ = (0 : Surreal.{u}) from h).trans_lt p,fun _ h => False.elim h⟩,
      fun z h => w.trans (low z (h.1 0 rfl))⟩
  apply unique_value (first _ (onto 0).choose.pos ?_) (first _ zero_lt_one ?_)
  · simpa only [length_zero,opow_zero] using omega_upper (0 : Surreal.{u})
  · rw [← emb_unit,length_ordinal]

/-- A sign prefix of the exponent is represented by a scale on the branch. -/
theorem om_prior {x y : Surreal.{u}} (p : Prior x y) : Prior (omegaMap x) (omegaMap y) := by
  obtain ⟨d,rfl⟩ := onto x
  obtain ⟨e,rfl⟩ := onto y
  refine ⟨?_,fun h => p.2 (om_strict.injective h)⟩
  rw [scale_value,scale_value]
  let i := length (power d)
  have hi : i < e.exponent.len := (prior_shorter p).trans_eq (power_matches e).1
  have l := ((word e.val).rank_iff e.atScale (word e.val).len i).mp hi
  obtain ⟨q,hq⟩ := (word e.val).member e.atScale i l
  have lt : length q.val < length e.val := hq.1.trans_lt l
  have m : Matches (word e.val) (length q.val) q.val := by rw [hq.1]; exact hq
  have g := Scale.exponent_branch m lt.le
  have eq := (word e.val).at_rank e.atScale
    (show length q.val < (word e.val).len → e.atScale (length q.val) from fun _ => ⟨q,m⟩)
  rw [((word e.val).increasing e.atScale).injective (eq.trans hq.1)] at g
  have h : d.exponent.branch e.exponent i := by
    refine ⟨(power_matches d).1.symm,fun j hj => ?_⟩
    rw [← power_sym,← power_sym]
    simp only [Word.sym,if_pos (show j < (word (power d)).len from hj),
      if_pos (hj.trans_le p.1.1),p.1.2 j hj]
  rw [Scale.branch_unique h g]
  refine ⟨lt.le,fun j hj => ?_⟩
  have s := m.2 j hj
  rw [Word.sym,Word.sym,if_pos hj,if_pos (show j < (word e.val).len from hj.trans lt)] at s
  split_ifs at s <;> simp_all

theorem iterate : StrictMono (omegaMap.{u} ∘ omegaMap) ∧
    (∀ x y : Surreal.{u}, Prior x y → Prior (omegaMap (omegaMap x)) (omegaMap (omegaMap y))) ∧
    omegaMap (omegaMap (0 : Surreal.{u})) ≠ omegaMap 0 ∧
    omegaMap (omegaMap (omegaMap (0 : Surreal.{u}))) ≠ omegaMap (omegaMap 0) := by
  have l : (0 : Surreal.{u}) < omegaMap 0 := by rw [om_zero]; exact zero_lt_one
  exact ⟨om_strict.comp om_strict,fun _ _ p => om_prior (om_prior p),
    (om_strict l).ne',(om_strict (om_strict l)).ne'⟩

theorem infinite_value {x : Surreal.{u}} (p : 0 < x) (n : ℕ) : (n : Surreal) < omegaMap x := by
  let e := (onto x).choose
  let d := (onto (0 : Surreal.{u})).choose
  have one : d.val = 1 := om_zero
  have l : d.val < e.val := om_strict p
  by_contra! k
  apply Scale.smaller l
  refine ⟨n,?_⟩
  rw [abs_of_pos e.pos,abs_of_pos d.pos,one,mul_one]
  exact k

theorem exponent_pos {r : Surreal.{u}} (hr : r ∈ infinityCut.R) :
    ∃ e : Scale.{u}, 0 < power e ∧ Dom e.val r := by
  have rp : 0 < r := by simpa using hr 0
  obtain ⟨e,l,h⟩ := Scale.exists_scale rp.ne'
  refine ⟨e,?_,h⟩
  apply lt_of_not_ge
  intro he
  have b := om_strict.monotone he
  rw [scale_value,om_zero] at b
  obtain ⟨n,g⟩ := l
  rw [abs_of_pos rp,abs_of_pos e.pos] at g
  exact (hr n).not_le (g.trans (by simpa using mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)))

theorem omega_square_gap :
    Approaches (fun x : Surreal.{u} => omegaMap (x*x)) 0 infinityCut := by
  rintro l ⟨n,b⟩ r hr
  obtain ⟨e,p,h⟩ := exponent_pos hr
  have rp : 0 < r := by simpa using hr 0
  refine ⟨min 1 (power e),lt_min zero_lt_one p,?_⟩
  intro x hx
  rw [Near,_root_.sub_zero] at hx
  obtain ⟨k,t⟩ := lt_min_iff.mp hx.2
  have q : 0 < x*x := mul_self_pos.mpr (abs_pos.mp hx.1)
  refine ⟨b.trans_lt (infinite_value q n),?_⟩
  have u : x*x < power e := by
    rw [← abs_of_pos q,abs_mul]
    exact (mul_lt_of_lt_one_right hx.1 k).trans t
  let d := (onto (x*x)).choose
  have v : d.val < e.val := (om_strict u).trans_eq (scale_value e)
  apply lt_of_not_ge
  intro w
  exact Scale.smaller v (h.trans (Dom.of_le (by rw [abs_of_pos rp,abs_of_pos d.pos]; exact w)))

theorem omega_square_failure :
    ¬ CauchyAt (fun x : Surreal.{u} => omegaMap (x*x)) 0 :=
  infinity_not_cauchy omega_square_gap

/-- All the witnesses in X are already available at the first infinite height. -/
theorem chain {T U : Ordinal.{u}} (t : omega0 ≤ T) (u : T < U) :
    Prior (S X T) (S X U) := by
  apply (local_coherence X u).mpr
  rintro z _ ⟨x,⟨_,hx⟩,v⟩
  refine ⟨x,⟨?_,hx⟩,v⟩
  rw [trace_eq] at hx
  obtain ⟨n,rfl⟩ := hx
  change length (n : Surreal.{u}) < T
  rw [← finite_value,length_ordinal]
  exact (nat_lt_omega0 n).trans_le t

theorem chain_no_endpoint {H : Ordinal.{u} → Ordinal.{u}} (h : Final H) :
    ¬ Converges (fun j => S X (H j)) := by
  rintro (⟨s,v⟩ | d | u)
  · exact no_sup s ((sup_limit h).mp v)
  · have e : X.{u} = ∅ := (sup_off h).mp d
    rw [trace_eq] at e
    exact (Set.range_nonempty _).ne_empty e
  · exact ((sup_on h).mp u) ⟨toSurreal omega0, fun _ hx => hx.2.1.le⟩
end Dissertation.CutReview
