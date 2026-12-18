import SurrealAnalysis.Surds.Products

/-! B052. Length control along an actual, possibly transfinite, support.
Every sign belongs to some active term by B045 coverage. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B045 Dissertation.B045.Scale Dissertation.B047
open Dissertation.B060 (length leading leading_mono rho length_add_le length_zero)
open scoped NaturalOps

/-- The length estimate of van den Dries and Ehrlich, Lemma 4.2(3).
The omitted prefix at a limit is controlled pointwise by coverage. -/
theorem support_length (x : Surreal.{u}) (D : Ordinal.{u})
    (bd : ∀ e ∈ active x, length (term x e) ≤ D) : length x ≤ nu x ⨳ D := by
  let t := supportScan x
  have cover : ∀ k : Ordinal.{u}, ∀ e ∈ active x, t.before e = k →
      length (e.strict.trunc x) ≤ Order.succ k ⨳ D := by
    intro k
    induction k using Ordinal.induction with
    | h k ih =>
      intro e _ pos
      have prior : length (e.weak.trunc x) ≤ k ⨳ D := by
        by_contra! l
        obtain ⟨d,h,_⟩ := coverage x (l.trans_le (e.weak.shorter x))
        have lt : e.val < d.val := by
          rcases lt_trichotomy e.val d.val with gt|eq|lt
          · exact gt
          · rw [ext_val eq] at l
            exact False.elim <| l.not_le h.1
          · exact False.elim <| l.not_le ((term_prefix e x).1.trans ((ordered lt x).trans h.1))
        have before : t.before d < k := (t.step d e h.active lt).trans_eq pos
        exact h.2.not_le ((ih _ before d h.active rfl).trans
          (nmul_le_nmul_right (Order.succ_le_iff.mpr before) D))
      have a := (length_add_le (e.weak.trunc x) (term x e)).trans
        (nadd_le_nadd prior (bd e (by assumption)))
      rwa [term,_root_.add_sub_cancel,← succ_nmul] at a
  by_contra! l
  obtain ⟨e,h,_⟩ := coverage x l
  exact h.2.not_le ((cover _ e h.active rfl).trans
    (nmul_le_nmul_right (Order.succ_le_iff.mpr (t.inside e h.active)) D))

theorem block_rho (x : Surreal.{u}) (D : Ordinal.{u})
    (bd : ∀ e ∈ active x, length (term x e) ≤ D) :
    rho x ≤ leading (nu x) ⨳ leading D := by
  rw [← leading_product]
  exact leading_mono (support_length x D bd)

/-- The prefix containing the first i terms, or the entire input if exhausted. -/
def takeTerms (x : Surreal.{u}) (i : Ordinal.{u}) : Surreal.{u} :=
  if h : i < nu x then ((supportScan x).full i h).choose.weak.trunc x else x

theorem take_coeff (x : Surreal.{u}) (i : Ordinal.{u}) (e : Scale.{u}) :
    coeff (takeTerms x i) e = if (supportScan x).before e < i then coeff x e else 0 := by
  by_cases a : e ∈ active x
  · unfold takeTerms
    split
    next h =>
      let d := ((supportScan x).full i h).choose
      obtain ⟨hd,eq⟩ := ((supportScan x).full i h).choose_spec
      have test : d.val < e.val ↔ (supportScan x).before e < i := by
        rw [← eq]
        exact ⟨(supportScan x).step e d a, (supportScan x).ordered e a d hd⟩
      rw [weak_coeff,if_congr test rfl rfl]
    next h =>
      rw [if_pos (((supportScan x).inside e a).trans_le (le_of_not_gt h))]
  · have empty : coeff x e = 0 := not_ne_iff.mp (fun h => a (e.nonzero_iff.mp h))
    unfold takeTerms
    split <;> simp [weak_coeff,empty]

theorem take_zero (x : Surreal.{u}) : takeTerms x 0 = 0 := by
  apply coeff_injective
  funext e
  rw [take_coeff,if_neg (not_lt_of_ge (Ordinal.zero_le _))]
  exact (map_zero e.coordinate).symm

def segment (x : Surreal.{u}) (l r : Ordinal.{u}) := takeTerms x r - takeTerms x l

theorem segment_coeff (x : Surreal.{u}) {l r : Ordinal.{u}} (h : l ≤ r) (e : Scale.{u}) :
    coeff (segment x l r) e =
      if l ≤ (supportScan x).before e ∧ (supportScan x).before e < r then coeff x e else 0 := by
  have a := congrFun (coeff_add (segment x l r) (takeTerms x l)) e
  rw [show segment x l r + takeTerms x l = takeTerms x r by rw [segment,sub_add_cancel],
    Pi.add_apply,take_coeff,take_coeff] at a
  rcases lt_or_ge ((supportScan x).before e) l with b|b
  · rw [if_pos (b.trans_le h),if_pos b] at a
    simpa [b.not_le] using (add_right_cancel (a.symm.trans (zero_add _).symm))
  · rw [if_neg (not_lt.mpr b),add_zero] at a
    simpa [b] using a.symm

theorem segment_term (x : Surreal.{u}) {l r : Ordinal.{u}} (h : l ≤ r)
    {e : Scale.{u}} (he : e ∈ active (segment x l r)) :
    term (segment x l r) e = term x e := by
  have ne := e.nonzero_iff.mpr he
  rw [segment_coeff x h] at ne
  split at ne
  next b =>
    apply coeff_injective
    funext d
    rw [term_coeff,term_coeff]
    split
    next eq =>
      rw [← ext_val eq,segment_coeff x h,if_pos b]
    next => rfl
  next => exact False.elim (ne rfl)

/-- Consecutive blocks of the collected output, including infinite blocks.
A block may also be empty. Neither pair nor weak length estimates are inputs. -/
theorem block_product (a b : Surreal.{u}) (n : ℕ) (k D : ℕ → Ordinal.{u})
    (start : k 0 = 0) (last : k n = nu (a*b)) (inc : Monotone k)
    (bd : ∀ j < n, ∀ e ∈ active (segment (a*b) (k j) (k (j+1))),
      length (term (a*b) e) ≤ D j)
    (small : ∀ j < n, leading (nu (segment (a*b) (k j) (k (j+1)))) ⨳ leading (D j)
      ≤ rho a ⨳ rho b) : rho (a*b) ≤ rho a ⨳ rho b := by
  let u := fun j => takeTerms (a*b) (k j)
  have eq : ∑ j ∈ Finset.range n, (u (j+1) - u j) = a*b := by
    rw [Finset.sum_range_sub]
    simp only [u,start,take_zero,_root_.sub_zero,last]
    rw [takeTerms,dif_neg (lt_irrefl _)]
  have all (j : ℕ) (hj : j < n) : rho (u (j+1) - u j) ≤ rho a ⨳ rho b := by
    refine (block_rho _ (D j) ?_).trans (small j hj)
    intro e he
    exact (congrArg length (segment_term (a*b) (inc (Nat.le_succ j)) he)).trans_le (bd j hj e he)
  have h := sum_rho (Finset.range n) (fun j => u (j+1) - u j) (rho a ⨳ rho b)
    (fun j hj => all j (Finset.mem_range.mp hj))
  rw [eq] at h
  exact h


/-- Every support index is paid for by a strict increase of birthday. -/
theorem support_shorter (x : Surreal.{u}) : nu x ≤ length x := by
  let t := supportScan x
  have prior : ∀ i : Ordinal.{u}, ∀ e ∈ active x, t.before e = i →
      i ≤ length (e.weak.trunc x) := by
    intro i
    induction i using Ordinal.induction with
    | h i ih =>
      intro e he q
      by_contra! l
      obtain ⟨d,hd,r⟩ := t.full _ (l.trans (q ▸ t.inside e he))
      have gt : e.val < d.val := t.ordered d hd e he (r.trans_lt (l.trans_eq q.symm))
      exact ((ih _ l d hd r).trans_lt (grows hd)).not_le (ordered gt x)
  by_contra! l
  obtain ⟨e,h,q⟩ := t.full _ l
  exact ((prior _ e h q).trans_lt (grows h)).not_le (e.strict.shorter x)

theorem sharp_cutoff (x : Surreal.{u}) (d : Ordinal.{u}) :
    rho x ≤ omega0 ^ d ↔ length x < omega0 ^ d * omega0 := by
  rw [← opow_succ,← below_power]
  by_cases z : length x = 0
  · simp only [rho,leading,if_pos z]
    exact iff_of_true (Ordinal.zero_le _) (opow_pos _ omega0_pos)
  simp only [rho,leading,if_neg z,opow_le_opow_iff_right one_lt_omega0,
    opow_lt_opow_iff_right one_lt_omega0,Order.lt_succ_iff]

theorem weak_from_terms (x y : Surreal.{u})
    (each : ∀ e ∈ active (x*y), rho (term (x*y) e) ≤ rho x ⨳ rho y) :
    rho (x*y) ≤ omega0 ⨳ (rho x ⨳ rho x) ⨳ (rho y ⨳ rho y) := by
  let P := rho x ⨳ rho y
  have hp : Principal (· ♯ ·) P := principal_product (head_principal _) (head_principal _)
  have terms : ∀ e ∈ active (x*y), length (term (x*y) e) ≤ P ⨳ omega0 := by
    intro e he
    obtain ⟨n,hn⟩ := head_multiple (length (term (x*y) e))
    exact hn.trans ((nmul_le_nmul_right (each e he) n).trans
      (nmul_le_nmul_left (nat_lt_omega0 n).le P))
  have s : leading (nu (x*y)) ≤ P := by
    have u := (nu_mul x y).trans ((nmul_le_nmul_right (support_shorter x) _).trans
      (nmul_le_nmul_left (support_shorter y) _))
    simpa only [leading_product] using leading_mono u
  have w : leading omega0.{u} = omega0 := by simpa using leading_power (1:Ordinal.{u})
  have b := (block_rho _ _ terms).trans (nmul_le_nmul_right s _)
  rw [leading_product,principal_fixed hp,w] at b
  refine b.trans_eq ?_
  unfold P
  rw [nmul_comm _ omega0, ← nmul_assoc, nmul_comm _ omega0, nmul_assoc,
    ← nmul_assoc (rho x ⨳ rho y),nmul_assoc (rho x) (rho y) (rho x),
    nmul_comm (rho y) (rho x),← nmul_assoc (rho x),nmul_assoc (rho x ⨳ rho x),
    nmul_assoc omega0]

theorem weak_from_pairs {x y : Surreal.{u}} (p : PairLength x y) :
    rho (x*y) ≤ omega0 ⨳ (rho x ⨳ rho x) ⨳ (rho y ⨳ rho y) :=
  weak_from_terms x y (fun e _ => collected_bound p e)

end Dissertation.SurdReview
