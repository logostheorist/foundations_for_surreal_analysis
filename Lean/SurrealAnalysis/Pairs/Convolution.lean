import SurrealAnalysis.Pairs.CoefficientProduct
noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045 Dissertation.B045.Scale
variable {e f d : Scale.{u}} {x y : Surreal.{u}}

def fiber (x y : Surreal.{u}) (d : Scale.{u}) :=
  {p : Scale.{u} × Scale.{u} | p.1 ∈ active x ∧ p.2 ∈ active y ∧ p.1.val*p.2.val = d.val}

theorem unique_right (h : e.val*f.val = d.val) {g : Scale.{u}} (t : e.val*g.val = d.val) :
    f = g := Scale.ext_val (mul_left_cancel₀ e.pos.ne' (h.trans t.symm))

theorem finite_fiber (x y : Surreal.{u}) (d : Scale.{u}) : (fiber x y d).Finite := by
  classical
  let S := fiber x y d
  have dec : ∀ p ∈ S, ∀ q ∈ S, p.1.val < q.1.val → q.2.val < p.2.val := by
    intro p hp q hq l
    apply lt_of_not_ge
    intro u
    exact (mul_lt_mul_of_pos_right l p.2.pos).not_le
      ((mul_le_mul_of_nonneg_left u q.1.pos.le).trans_eq (hq.2.2.trans hp.2.2.symm))
  have dec' : ∀ p ∈ S, ∀ q ∈ S, p.2.val < q.2.val → q.1.val < p.1.val := by
    intro p hp q hq l
    apply lt_of_not_ge
    intro u
    exact (mul_lt_mul_of_pos_left l p.1.pos).not_le
      ((mul_le_mul_of_nonneg_right u q.2.pos.le).trans_eq (hq.2.2.trans hp.2.2.symm))
  have aux : ∀ b : active y, ∀ U ⊆ S, (∀ p ∈ U, b.val.val ≤ p.2.val) → U.Finite := by
    intro b
    induction b using (wf_support y).induction with
    | h b ih =>
      intro U sub low
      rcases U.eq_empty_or_nonempty with rfl|⟨p,hp⟩
      · exact Set.finite_empty
      let X := {a : active x | ∃ q ∈ U, q.1 = a.val}
      have nx : X.Nonempty := ⟨⟨p.1,(sub hp).1⟩,p,hp,rfl⟩
      obtain ⟨r,hr,eq⟩ := (wf_support x).min_mem X nx
      let V := U \ {r}
      have strict : ∀ q ∈ V, b.val.val < q.2.val := by
        intro q hq
        have l : q.1.val ≤ r.1.val := le_of_not_gt fun h =>
          (wf_support x).not_lt_min X nx
            (show (⟨q.1,(sub hq.1).1⟩ : active x) ∈ X from ⟨q,hq.1,rfl⟩)
            (by change (WellFounded.min _ X nx).val.val < q.1.val; rwa [← eq])
        have ne : q.1.val ≠ r.1.val := by
          intro a
          have eq1 := Scale.ext_val a
          have t := (sub hq.1).2.2
          rw [eq1] at t
          exact hq.2 (Prod.ext eq1 (unique_right t (sub hr).2.2))
        exact (low _ hr).trans_lt (dec _ (sub hq.1) _ (sub hr) (l.lt_of_ne ne))
      have fv : V.Finite := by
        rcases V.eq_empty_or_nonempty with h|⟨s,hs⟩
        · rw [h]; exact Set.finite_empty
        -- Choose the largest first coordinate, hence the smallest second.
        let Z := {a : active x | ∃ q ∈ V, q.1 = a.val}
        have nz : Z.Nonempty := ⟨⟨s.1,(sub hs.1).1⟩,s,hs,rfl⟩
        obtain ⟨t,ht,et⟩ := (wf_support x).min_mem Z nz
        apply ih ⟨t.2,(sub ht.1).2.1⟩ (strict _ ht) V (fun _ h => sub h.1)
        intro q hq
        exact le_of_not_gt fun l => (wf_support x).not_lt_min Z nz
          (show (⟨q.1,(sub hq.1).1⟩ : active x) ∈ Z from ⟨q,hq,rfl⟩)
          (by change (WellFounded.min _ Z nz).val.val < q.1.val; rw [← et]
              exact dec' _ (sub hq.1) _ (sub ht.1) l)
      exact (fv.insert r).subset (fun p h => (eq_or_ne p r).imp_right fun ne => ⟨h,ne⟩)
  rcases S.eq_empty_or_nonempty with w|⟨s,hs⟩
  · change S.Finite; rw [w]; exact Set.finite_empty
  let Z := {a : active x | ∃ q ∈ S, q.1 = a.val}
  have nz : Z.Nonempty := ⟨⟨s.1,hs.1⟩,s,hs,rfl⟩
  obtain ⟨t,ht,et⟩ := (wf_support x).min_mem Z nz
  apply aux ⟨t.2,ht.2.1⟩ S (Set.Subset.refl _)
  intro q hq
  exact le_of_not_gt fun l => (wf_support x).not_lt_min Z nz
    (show (⟨q.1,hq.1⟩ : active x) ∈ Z from ⟨q,hq,rfl⟩)
    (by change (WellFounded.min _ Z nz).val.val < q.1.val; rw [← et]
        exact dec' _ hq _ ht l)

open scoped Classical
theorem residual (x : Surreal.{u}) (e f : Scale.{u}) :
    coeff (x-term x e) f = if e = f then 0 else coeff x f := by
  classical
  change f.coordinate (x-term x e) = _
  rw [map_sub]
  change coeff x f - coeff (term x e) f = _
  rw [term_coeff]
  split
  next t => rw [Scale.ext_val t,if_pos rfl,_root_.sub_self]
  next t => rw [if_neg (fun u => t (congrArg Scale.val u)),_root_.sub_zero]

theorem one_pair (h : e.val*f.val = d.val) (x y : Surreal.{u}) :
    d.coordinate (term x e*y) = coeff x e * coeff y f := by
  have z : d.coordinate (term x e*(y-term y f)) = 0 := by
    change coeff _ _ = _
    by_contra ne
    obtain ⟨a,ha,b,hb,w⟩ := product_support (d.nonzero_iff.mp ne)
    rw [← Scale.nonzero_iff,term_coeff] at ha
    split at ha
    next l =>
      rw [← Scale.ext_val l] at w
      rw [← Scale.nonzero_iff,residual,if_pos (unique_right h w)] at hb
      exact hb rfl
    · exact ha rfl
  rw [mul_sub,map_sub,sub_eq_zero] at z
  rw [z,← show scaleProduct e f = d from Scale.ext_val h,
    coord_product (size_of_term x e) (size_of_term y f)]
  change coeff (term x e) e * coeff (term y f) f = _
  rw [term_coeff,term_coeff,if_pos rfl,if_pos rfl]

theorem convolution (x y : Surreal.{u}) (d : Scale.{u}) :
    coeff (x*y) d = ∑ p ∈ (finite_fiber x y d).toFinset, coeff x p.1 * coeff y p.2 := by
  classical
  suffices ∀ (F : Finset (Scale.{u} × Scale.{u})) (z : Surreal.{u}),
      (∀ p, p ∈ F ↔ p ∈ fiber z y d) →
      d.coordinate (z*y) = ∑ p ∈ F, coeff z p.1 * coeff y p.2 from
    this _ x (fun p => Set.Finite.mem_toFinset _)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro z h
    rw [Finset.sum_empty]
    change coeff _ _ = _
    by_contra ne
    obtain ⟨a,ha,b,hb,w⟩ := product_support (d.nonzero_iff.mp ne)
    exact Finset.not_mem_empty _ ((h (a,b)).mpr ⟨ha,hb,w⟩)
  | @insert p F hp ih =>
    intro z h
    have m := (h p).mp (Finset.mem_insert_self _ _)
    have diff : ∀ q ∈ F, p.1 ≠ q.1 := by
      intro q hq eq
      have w := ((h q).mp (Finset.mem_insert_of_mem hq)).2.2
      rw [← eq] at w
      exact hp ((Prod.ext eq (unique_right m.2.2 w)).symm ▸ hq)
    have u : ∀ q, q ∈ F ↔ q ∈ fiber (z-term z p.1) y d := by
      intro q
      simp only [fiber,Set.mem_setOf_eq,← Scale.nonzero_iff,residual]
      split
      next eq => simp [show q ∉ F from fun hq => diff _ hq eq]
      next ne =>
        have t := h q
        rw [Finset.mem_insert,or_iff_right (fun eq => ne (congrArg Prod.fst eq.symm))] at t
        simpa only [fiber,Set.mem_setOf_eq,← Scale.nonzero_iff] using t
    have t := ih _ u
    rw [sub_mul,map_sub,one_pair m.2.2] at t
    rw [Finset.sum_insert hp,← sub_eq_iff_eq_add',t]
    exact Finset.sum_congr rfl fun q hq => by rw [residual,if_neg (diff _ hq)]
end Dissertation.B047
