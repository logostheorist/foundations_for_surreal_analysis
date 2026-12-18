import SurrealAnalysis.Packing.In
/-! B052. Sharp submultiplicativity on Mathlib's surreal quotient. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y : Surreal.{u}} {d e f : Scale.{u}}

theorem upperPays (a : e ∈ active x) (h : Up e d) (l : e.val < d.val) :
    W d < weight (length x) (full x d) ∨ W d < weight (length x) (high x d) := by
  by_cases dy : dyadic (coeff x d)
  · right
    let s := {g : active x | g.val.val < d.val}
    have hs : s.Nonempty := ⟨⟨e,a⟩,l⟩
    let g := (wf_support x).min s hs
    have gd : g.val.val < d.val := (wf_support x).min_mem s hs
    have first (v : Scale.{u}) (hv : v ∈ active x) (lt : v.val < d.val) : v.val ≤ g.val.val :=
      le_of_not_gt fun b => (wf_support x).not_lt_min s hs (show (⟨v,hv⟩ : active x) ∈ s from lt) b
    apply upperDays g.property gd (interval_prefix (first e a l) gd.le h.1 (reflP _)) _ dy
    apply coeff_injective
    funext v
    rw [head,weak_coeff,strict_coeff]
    by_cases hv : v ∈ active x
    · have t : g.val.val < v.val ↔ d.val ≤ v.val :=
        ⟨fun r => le_of_not_gt fun z => r.not_le (first v hv z),fun r => gd.trans_le r⟩
      simp only [t]
    simp only [not_ne_iff.mp (mt v.nonzero_iff.mp hv),ite_self]
  left
  exact nonDyadicPays (d.nonzero_iff.mp fun eq => dy (eq.symm ▸ dyadic_zero)) dy

theorem inputs (a : e ∈ active x) (h : Up e d) :
    ∃ X, (X = full x ∨ X = high x) ∧ W d ≤ weight (length x) (X d) ∧
      (e.val < d.val → W d < weight (length x) (X d)) := by
  rcases h.2.eq_or_lt with eq|l
  · rw [← ext_val eq]
    exact ⟨_,.inl rfl,fullPays a,fun k => (lt_irrefl _ k).elim⟩
  rcases upperPays a h l with t|t
  · exact ⟨_,.inl rfl,t.le,fun _ => t⟩
  exact ⟨_,.inr rfl,t.le,fun _ => t⟩

theorem highPaid (h : ∃ i, high (x*y) d i) :
    ∃ X Y, (X = full x ∨ X = high x) ∧ (Y = full y ∨ Y = high y) ∧
      Paid (length x) (length y) (length (x*y)) X Y (high (x*y)) d := by
  obtain ⟨_,t,ht,v,l,g,_⟩ := h
  obtain ⟨a,ha,b,hb,eq⟩ := product_support ht
  have q : scaleProduct a b = t := ext_val eq
  obtain ⟨m,n,u,w,p⟩ := factorUp a b d (by rw [q]; exact highUp ht g l)
  obtain ⟨X,s,r,k⟩ := inputs ha u
  obtain ⟨Y,t',j,i⟩ := inputs hb w
  refine ⟨X,Y,s,t',m,n,p,highBound (principal_product (head_principal _) (head_principal _)) ?_ _⟩
  have v' := wProduct m n
  rw [show scaleProduct m n = d from ext_val p] at v'
  apply v'.trans_lt
  rcases u.2.eq_or_lt with am|am
  · have bn : b.val < n.val := w.2.lt_of_ne fun e' => l.ne (by rw [← eq,am,e',p])
    exact (nmul_lt_nmul_of_pos_left (i bn) (wpos m)).trans_le (nmul_le_nmul_right r _)
  exact (nmul_lt_nmul_of_pos_right (k am) (wpos n)).trans_le (nmul_le_nmul_left j _)

theorem nonDyadicPair (h : ¬dyadic (coeff (x*y) d)) :
    ∃ a ∈ active x, ∃ b ∈ active y, a.val*b.val = d.val ∧
      (¬dyadic (coeff x a) ∨ ¬dyadic (coeff y b)) := by
  by_contra! no
  apply h
  rw [convolution]
  -- B046.FiniteClosure's dyadic product calculation, within this fiber.
  suffices all : ∀ F : Finset (Scale.{u} × Scale.{u}), (∀ p ∈ F, p ∈ fiber x y d) →
      dyadic (∑ p ∈ F, coeff x p.1 * coeff y p.2) from
    all _ (fun _ p => (finite_fiber x y d).mem_toFinset.mp p)
  classical
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty]; exact dyadic_zero
  | @insert p F hp ih =>
    intro sub
    rw [Finset.sum_insert hp]
    apply dyadic_add _ (ih (fun _ t => sub _ (Finset.mem_insert_of_mem t)))
    obtain ⟨a,b,k⟩ := sub _ (Finset.mem_insert_self _ _)
    obtain ⟨⟨n,u,r⟩,⟨m,v,s⟩⟩ := no _ a _ b k
    exact ⟨n+m,u*v,by rw [pow_add,mul_mul_mul_comm,r,s,Int.cast_mul]⟩

theorem bodyPaid (h : d ∈ active (x*y)) :
    Paid (length x) (length y) (length (x*y)) (full x) (full y) (body (x*y)) d := by
  by_cases dy : dyadic (coeff (x*y) d)
  · obtain ⟨a,ha,b,hb,g⟩ := product_support h
    have u := wProduct a b
    rw [show scaleProduct a b = d from ext_val g] at u
    exact ⟨a,b,g,((bodyDyadic h dy).trans u).trans ((nmul_le_nmul_right (fullPays ha) _).trans
      (nmul_le_nmul_left (fullPays hb) _))⟩
  obtain ⟨a,ha,b,hb,g,r⟩ := nonDyadicPair dy
  refine ⟨a,b,g,bodyBound h (principal_product (head_principal _) (head_principal _)) ?_⟩
  have u := wProduct a b
  rw [show scaleProduct a b = d from ext_val g] at u
  apply u.trans_lt
  rcases r with r|r
  · exact (nmul_lt_nmul_of_pos_right (nonDyadicPays ha r) (wpos b)).trans_le
      (nmul_le_nmul_left (fullPays hb) _)
  exact (nmul_lt_nmul_of_pos_left (nonDyadicPays hb r) (wpos a)).trans_le
    (nmul_le_nmul_right (fullPays ha) _)

theorem highTotal (x y : Surreal.{u}) :
    cost (length (x*y)) (high (x*y)) {d | ∃ i, high (x*y) d i} ≤ rho x ⨳ rho y := by
  let Pay := fun X Y => {d | Paid (length x) (length y) (length (x*y)) X Y (high (x*y)) d}
  have pair (X Y : Row.{u}) (hx : Sorted (length x) X) (hy : Sorted (length y) Y) :
      cost (length (x*y)) (high (x*y)) (Pay X Y) ≤ rho x ⨳ rho y :=
    packing _ _ hx hy (highSorted _) (fun _ h => h)
  let S := fun X => Pay X (full y) ∪ Pay X (high y)
  have total (X : Row.{u}) (hx : Sorted (length x) X) :
      cost (length (x*y)) (high (x*y)) (S X) ≤ rho x ⨳ rho y :=
    (combine (fun _ h => h)).trans (max_le (pair X _ hx (fullSorted _)) (pair X _ hx (highSorted _)))
  refine (combine ?_).trans (max_le (total _ (fullSorted _)) (total _ (highSorted _)))
  intro d h
  obtain ⟨X,Y,hx,hy,w⟩ := highPaid (x := x) (y := y) (d := d) h
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact .inl (.inl w)
  · exact .inl (.inr w)
  · exact .inr (.inl w)
  · exact .inr (.inr w)

/-- The unrestricted sharp surd inequality (Theorem 49). -/
theorem surd_product (x y : Surreal.{u}) : rho (x*y) ≤ rho x ⨳ rho y := by
  have t : cost (length (x*y)) (body (x*y)) (active (x*y)) ≤ rho x ⨳ rho y :=
    packing _ _ (fullSorted x) (fullSorted y) (bodySorted _) (fun _ => bodyPaid)
  change leading (length (x*y)) ≤ _
  rw [← mass_all (length (x*y))]
  refine (wmerge ?_).trans (max_le t (highTotal x y))
  intro i h _
  rcases daySplit h with ⟨e,p⟩|⟨e,p⟩
  · exact .inl ⟨e,p.1,p⟩
  exact .inr ⟨e,⟨i,p⟩,p⟩

/-- One finite multiplier for all proper collected prefixes. -/
theorem uniform_prefixes (x y : Surreal.{u}) :
    ∃ N : ℕ, ∀ i < nu (x*y), length (takeTerms (x*y) i) ≤ (rho x ⨳ rho y) * N := by
  let P := rho x ⨳ rho y
  have pr : Principal (· ♯ ·) P := principal_product (head_principal _) (head_principal _)
  have h := surd_product x y
  rcases (principal_add_iff_zero_or_omega0_opow.mp (show Principal (· + ·) P from
      fun a b u v => (add_le_nadd a b).trans_lt (pr u v))) with hz|⟨d,hd⟩
  · have u := (leading_zero _).mp ((h.trans_eq hz).antisymm (Ordinal.zero_le _))
    exact ⟨0,(prefix_bound _ _).mpr (fun _ _ => (Ball.shorter _ _).trans
      (u.le.trans (Ordinal.zero_le _)))⟩
  have l := (sharp_cutoff _ d).mp (h.trans_eq hd.symm)
  obtain ⟨k,hk,b⟩ := (lt_mul_of_limit isLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp hk
  exact ⟨n,(prefix_bound _ _).mpr (fun _ _ => (Ball.shorter _ _).trans
    (b.le.trans_eq (congrArg (fun r => r * (n : O)) hd)))⟩

/-- The collected-term bound now follows for every scale, including
canceled fibers, with no separate hypothesis on pure products. -/
theorem collected_surd (x y : Surreal.{u}) (d : Scale.{u}) :
    rho (term (x*y) d) ≤ rho x ⨳ rho y :=
  (term_rho (x*y) d).trans (surd_product x y)

/-- The three conditions in the dissertation's definition of
pseudo-absolute value, with natural arithmetic on the codomain. -/
theorem pseudo_absolute_value (x y : Surreal.{u}) :
    (rho x = 0 ↔ x = 0) ∧ rho (x*y) ≤ rho x ⨳ rho y ∧ rho (x+y) ≤ rho x ♯ rho y := by
  refine ⟨?_,surd_product x y,(rho_add x y).trans (max_le le_self_nadd ?_)⟩
  · change leading (length x) = 0 ↔ x = 0
    rw [leading_zero]
    exact ⟨fun h => (prefix_unique (zeroPre x) (reflP x) (length_zero.trans h.symm)).symm,
      fun h => h.symm ▸ length_zero⟩
  · rw [nadd_comm]
    exact le_self_nadd

end Dissertation.B052
