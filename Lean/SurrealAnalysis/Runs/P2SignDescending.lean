import SurrealAnalysis.Runs.P2SignReal

/-! Cardinal bounds for descending sequences of exponent words. Stabilize
one sign at a time along a putative sequence of regular successor length.
This avoids assuming any unproved cardinal estimate for sign pairs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B047 (nu power power_lt supportScan)
open Dissertation.B060 (length)
open Ordinal _root_.Order Cardinal

variable {K : Cardinal.{u}} {m n : Ordinal.{u}} {f : Ordinal.{u} → Surreal.{u}}

def Descends (f : Ordinal.{u} → Surreal.{u}) (n : Ordinal.{u}) :=
  ∀ i j, i < j → j < n → f j < f i

def ConstantAt (f : Ordinal.{u} → Surreal.{u}) (n k : Ordinal.{u}) :=
  ∃ b < n, ∀ i, b ≤ i → i < n → (word (f i)).sym k = (word (f b)).sym k

theorem common_tail (inf : ℵ₀ ≤ K) (b : m.card ≤ K)
    (h : ∀ k < m, ConstantAt f (succ K).ord k) :
    ∃ v < (succ K).ord, ∀ i, v ≤ i → i < (succ K).ord →
      ∀ k < m, (word (f i)).sym k = (word (f v)).sym k := by
  choose t lt p using h
  let v := bsup.{u,u} m t
  have l : v < (succ K).ord := bsup_lt_ord_of_isRegular (isRegular_succ inf)
    (lt_succ_iff.mpr b) lt
  refine ⟨v,l,?_⟩
  intro i hi u k hk
  have le : t k hk ≤ v := Ordinal.le_bsup t k hk
  exact (p _ hk _ (le.trans hi) u).trans (p _ hk _ le l).symm

theorem settles (inf : ℵ₀ ≤ K) (d : Descends f (succ K).ord)
    (b : m.card ≤ K) : ConstantAt f (succ K).ord m := by
  classical
  induction m using Ordinal.induction with
  | h m ih =>
    obtain ⟨v,l,p⟩ := common_tail inf b (fun k h => ih k h ((card_le_card h.le).trans b))
    let Q := fun n : ℕ => ∃ i, v ≤ i ∧ i < (succ K).ord ∧ (word (f i)).sym m = n
    have h : ∃ n, Q n := ⟨_,v,le_rfl,l,rfl⟩
    obtain ⟨j,jv,jl,je⟩ := Nat.find_spec h
    refine ⟨j,jl,?_⟩
    intro i ji il
    have le : (word (f j)).sym m ≤ (word (f i)).sym m :=
      je.trans_le (Nat.find_min' h ⟨i,jv.trans ji,il,rfl⟩)
    rcases ji.eq_or_lt with e|lt
    · rw [e]
    refine le_antisymm (le_of_not_gt fun g => ?_) le
    exact (d _ _ lt il).not_le (Address.compare.mp ⟨m,fun k hk =>
      (p _ jv jl _ hk).trans (p _ (jv.trans ji) il _ hk).symm,g⟩).le

theorem descending_card (inf : ℵ₀ ≤ K) (d : Descends f n) (b : m.card ≤ K)
    (l : ∀ i < n, length (f i) ≤ m) : n.card ≤ K := by
  by_contra! h
  have q := Cardinal.ord_le.mpr (succ_le_iff.mpr h)
  have u : Descends f (succ K).ord := fun i j p r => d i j p (r.trans_le q)
  obtain ⟨v,t,p⟩ := common_tail inf b (fun k h =>
    settles inf u ((card_le_card h.le).trans b))
  have s := (Cardinal.isLimit_ord (inf.trans (le_succ _))).succ_lt t
  obtain ⟨i,_,g⟩ := Address.ordered (u v _ (lt_succ _) s)
  rcases lt_or_ge i m with r|r
  · rw [p _ (le_succ _) s i r] at g
    exact lt_irrefl _ g
  have w (k) (hk : k < (succ K).ord) : (word (f k)).len ≤ i := (l _ (hk.trans_le q)).trans r
  rw [Word.sym,Word.sym,if_neg (not_lt.mpr (w _ s)),if_neg (not_lt.mpr (w _ t))] at g
  exact lt_irrefl _ g

variable (x : Surreal.{u})

def exponent (i : Ordinal.{u}) :=
  if h : i < nu x then power (Blocks.key x i h) else 0

theorem exponent_descends : Descends (exponent x) (nu x) := by
  intro i j h l
  obtain ⟨a,b⟩ := Blocks.key_spec x (h.trans l)
  obtain ⟨p,q⟩ := Blocks.key_spec x l
  rw [exponent,exponent,dif_pos l,dif_pos (h.trans l),power_lt]
  exact (supportScan x).ordered _ a _ p (b.trans_lt (h.trans_eq q.symm))

def lengthsSup := ⨆ i : Set.Iio (nu x), length (exponent x i.val)

theorem support_by_lengths :
    (nu x).card ≤ max (lengthsSup x).card ℵ₀ := by
  refine descending_card (le_max_right _ _) (exponent_descends x) (le_max_left _ _) ?_
  intro i hi
  exact Ordinal.le_iSup (fun k : Set.Iio (nu x) => length (exponent x k.val)) ⟨_,hi⟩

theorem exponent_mem (e : Scale.{u}) (h : e ∈ Scale.active x) :
    ∃ i < nu x, exponent x i = power e := by
  have lt : (supportScan x).before e < nu x := (supportScan x).inside _ h
  obtain ⟨a,b⟩ := Blocks.key_spec x lt
  have eq : Blocks.key x _ lt = e := Scale.ext_val (le_antisymm
      (le_of_not_gt fun g => ((supportScan x).step _ _ a g).ne b)
      (le_of_not_gt fun g => ((supportScan x).step _ _ h g).ne b.symm))
  exact ⟨_,lt,by rw [exponent,dif_pos lt,eq]⟩

theorem length_by_exponents :
    (length x).card ≤ max (lengthsSup x).card ℵ₀ := by
  refine support_card (le_max_right _ _) (support_by_lengths x) ?_
  intro e he
  obtain ⟨i,l,t⟩ := exponent_mem x e he
  rw [← t]
  exact le_max_of_le_left (card_le_card
    (Ordinal.le_iSup (fun k : Set.Iio (nu x) => length (exponent x k.val)) ⟨_,l⟩))

theorem charged_support (h : ∃ e ∈ Scale.active x, power e ≠ 0) :
    (nu x).card ≤ (exponentSup x).card := by
  have le (i) (hi : i < nu x) : length (exponent x i) * omega0 ≤ exponentSup x := by
    rw [exponent,dif_pos hi]
    exact Ordinal.le_iSup (fun k : Set.Iio (nu x) =>
      length (power (Blocks.key x k.val k.property)) * omega0) ⟨_,hi⟩
  refine (support_by_lengths x).trans (max_le (card_le_card (Ordinal.iSup_le ?_)) ?_)
  · intro i
    apply le_trans _ (le _ i.property)
    simpa only [mul_one] using mul_le_mul_left' one_lt_omega0.le (length (exponent x i.val))
  obtain ⟨e,a,t⟩ := h
  obtain ⟨i,l,b⟩ := exponent_mem x e a
  have z := le i l
  rw [b] at z
  have q := card_le_card z
  rw [card_mul,card_omega0] at q
  exact (Cardinal.le_mul_left (mt Ordinal.card_eq_zero.mp (mt length_eq_zero_iff.mp t))).trans q

open Dissertation.Phase2.Cuesta
open Dissertation.CutReview (om_zero)
open Dissertation.SurdReview (scale_value)

theorem support_failure_iff :
    (exponentSup x).card < (nu x).card ↔ x ≠ 0 ∧ ∃ r : ℝ, x = real r := by
  constructor
  · intro h
    have only (d : Scale.{u}) (a : d ∈ Scale.active x) : d.val = 1 := by
      have z : power d = 0 := by
        by_contra n
        exact h.not_le (charged_support x ⟨_,a,n⟩)
      rw [← scale_value,z,om_zero]
    have p : x ≠ 0 := fun z => by
      rw [(Dissertation.B047.nu_zero_iff x).mpr z,card_zero] at h
      exact h.not_le (Cardinal.zero_le _)
    refine ⟨p,Scale.coeff x unitScale,?_⟩
    apply Scale.coeff_injective
    funext d
    rw [real_coeff]
    split
    next s => rw [Scale.ext_val (s.symm.trans unit_val.symm)]
    next s => exact not_ne_iff.mp (fun t => s (only d (d.nonzero_iff.mp t)).symm)
  rintro ⟨n,r,eq⟩
  have z : exponentSup x = 0 := by
    refine le_antisymm (Ordinal.iSup_le ?_) (Ordinal.zero_le _)
    intro i
    let e := Blocks.key x i.val i.property
    have u : e.val = 1 := by
      have a : Scale.coeff x e ≠ 0 := e.nonzero_iff.mpr (Blocks.key_spec x i.property).1
      rw [eq,real_coeff] at a
      exact (of_not_not fun q => a (if_neg q)).symm
    have p : power e = 0 := Dissertation.CutReview.om_strict.injective (by
      rw [scale_value,u,om_zero])
    rw [p,Dissertation.B060.length_zero,zero_mul]
  rw [z,card_zero,zero_lt_card,Ordinal.pos_iff_ne_zero]
  exact mt (Dissertation.B047.nu_zero_iff _).mp n

end Dissertation.Phase2.Signs.Facts
