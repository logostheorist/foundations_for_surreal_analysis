import SurrealAnalysis.NormalForms.P2CuestaScales
import SurrealAnalysis.Limits.ProductLimit
import SurrealAnalysis.Limits.Adjacent
import SurrealAnalysis.Limits.ReciprocalEstimate

/-! §2.4.3. Two-sided limits, gap brackets and all numerical limit laws. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview Dissertation.Limits
variable {f g : Surreal.{u} → Surreal.{u}} {a b c l m : Surreal.{u}}

theorem numeric_add (hf : Numeric f a l) (hg : Numeric g a m) :
    Numeric (fun x => f x + g x) a (l+m) := by
  apply deltaep.mpr
  intro ε hε
  obtain ⟨d,hd,h⟩ := (deltaep.mp hf (ε/2) (half_pos hε)).both
    (deltaep.mp hg (ε/2) (half_pos hε))
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨u,v⟩ := h x hx
  rw [show f x + g x - (l+m) = f x-l + (g x-m) by abel]
  exact (abs_add _ _).trans_lt ((add_lt_add u v).trans_eq (add_halves ε))

theorem numeric_const (a k : Surreal.{u}) : Numeric (fun _ => k) a k := by
  apply deltaep.mpr
  exact fun ε hε => ⟨1,zero_lt_one,fun _ _ => by simpa⟩

theorem numeric_scalar (hf : Numeric f a l) (k : Surreal.{u}) :
    Numeric (fun x => k * f x) a (k*l) := product_limit (numeric_const a k) hf

theorem numeric_sub (hf : Numeric f a l) (hg : Numeric g a m) :
    Numeric (fun x => f x - g x) a (l-m) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using numeric_add hf (numeric_scalar hg (-1))

theorem numeric_inverse (hf : Numeric f a l) (hl : l ≠ 0) :
    EventuallyAt a (fun x => f x ≠ 0) ∧ Numeric (fun x => 1/f x) a (1/l) ∧ 1/l ≠ 0 := by
  have v (ε : Surreal.{u}) (hε : 0 < ε) :
      EventuallyAt a (fun x => f x ≠ 0 ∧ |1/f x - 1/l| < ε) := by
    obtain ⟨d,hd,h⟩ := (deltaep.mp hf _ (half_pos (abs_pos.mpr hl))).both
      (deltaep.mp hf _ (half_pos (mul_pos (sq_pos_of_ne_zero hl) hε)))
    exact ⟨d,hd,fun x hx => (reciprocal_estimate hl hε (h x hx).1 (h x hx).2).2⟩
  obtain ⟨d,hd,h⟩ := v 1 zero_lt_one
  refine ⟨⟨d,hd,fun x hx => (h x hx).1⟩,deltaep.mpr ?_,one_div_ne_zero hl⟩
  intro ε hε
  obtain ⟨t,ht,k⟩ := v ε hε
  exact ⟨t,ht,fun x hx => (k x hx).2⟩

theorem numeric_quotient (hf : Numeric f a l) (hg : Numeric g a m) (hm : m ≠ 0) :
    Numeric (fun x => f x / g x) a (l/m) := by
  simpa only [one_div,div_eq_mul_inv,one_mul] using product_limit hf (numeric_inverse hg hm).2.1

theorem gap_approach {G : Sides.{u}} (h : OrdinaryGap G) :
    pair f a = G ↔ Approaches f a G := by
  constructor
  · rintro rfl l ⟨t,lt,u⟩ r ⟨s,sr,v⟩
    obtain ⟨d,hd,k⟩ := EventuallyAt.both u v
    exact ⟨d,hd,fun x hx => ⟨lt.trans (k x hx).1,(k x hx).2.trans sr⟩⟩
  · intro ha
    have low (t) (ht : t ∈ G.L) : Lower f a t := by
      obtain ⟨r,hr⟩ := h.2.2.2.1
      obtain ⟨d,hd,k⟩ := ha t ht r hr
      exact ⟨d,hd,fun x hx => (k x hx).1⟩
    have high (s) (hs : s ∈ G.R) : Upper f a s := by
      obtain ⟨l,hl⟩ := h.2.2.1
      obtain ⟨d,hd,k⟩ := ha l hl s hs
      exact ⟨d,hd,fun x hx => (k x hx).2⟩
    apply sides_ext
    · intro l
      constructor
      · rintro ⟨t,lt,u⟩
        exact (h.2.1 l).resolve_right fun hr => lt.asymm (cross u (high l hr))
      · intro hl
        by_contra bad
        exact h.2.2.2.2.1 ⟨l,hl,fun t ht => le_of_not_gt fun lt => bad ⟨t,lt,low t ht⟩⟩
    · intro r
      constructor
      · rintro ⟨s,sr,u⟩
        exact (h.2.1 r).resolve_left fun hl => sr.asymm (cross (low r hl) u)
      · intro hr
        by_contra bad
        exact h.2.2.2.2.2 ⟨r,hr,fun s hs => le_of_not_gt fun sr => bad ⟨s,sr,high s hs⟩⟩

theorem invariant_gap {G : Sides.{u}} (h : OrdinaryGap G) :
    G = analyticSides G h.1 := by
  have p : ¬∃ t, CutPoint G t := by
    rintro ⟨t,l|r⟩
    · exact h.2.2.2.2.1 ⟨t,l⟩
    · exact h.2.2.2.2.2 ⟨t,r⟩
  rw [analyticSides,section_eval h.1 h.2.1,analytic,dif_neg p]
  rfl

/-- A right-hand witness for the pole at zero. -/
theorem pole_witness (d p : Surreal.{u}) (hd : 0 < d) :
    ∃ t, 0 < t ∧ t < d ∧ p < 1/t := by
  let v := |p|+1
  have hv : 0 < v := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨t,ht,l⟩ := dense (lt_min hd (one_div_pos.mpr hv))
  obtain ⟨h,k⟩ := lt_min_iff.mp l
  exact ⟨t,ht,h,((le_abs_self p).trans_lt (lt_add_one _)).trans ((lt_one_div hv ht).mpr k)⟩

/-- The intersection in the active two-sided display gives two empty
classes for 1/x. The invariant-pair test still excludes a limit. -/
theorem pole_pair :
    pair (fun x : Surreal.{u} => 1/x) 0 = ⟨∅,∅⟩ := by
  apply sides_ext
  · intro l
    refine ⟨?_,fun h => False.elim h⟩
    rintro ⟨p,_,d,hd,g⟩
    obtain ⟨t,ht,h,k⟩ := pole_witness d (-p) hd
    have v := g (-t) (by rw [Near,sub_zero,abs_neg,abs_of_pos ht]; exact ⟨ht,h⟩)
    change p < 1/(-t) at v
    rw [div_neg] at v
    exact (not_le_of_lt (lt_neg.mp v) k.le).elim
  · intro r
    refine ⟨?_,fun h => False.elim h⟩
    rintro ⟨p,_,d,hd,g⟩
    obtain ⟨t,ht,h,k⟩ := pole_witness d p hd
    have v := g t (by rw [Near,sub_zero,abs_of_pos ht]; exact ⟨ht,h⟩)
    exact (v.asymm k).elim

theorem pole_no_invariance :
    let f : Surreal.{u} → Surreal.{u} := fun x => 1/x
    pair f 0 ≠ analyticSides (pair f 0) (pair_sep f 0) := by
  intro f
  have h : Presents (pair f 0) 0 := by
    change Presents (pair (fun x => 1/x) 0) 0
    rw [pole_pair]
    exact ⟨⟨fun _ t => False.elim t,fun _ t => False.elim t⟩,
      fun _ _ => by rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _⟩
  intro g
  have p := (num_iff (pair_sep f 0)).mpr h
  have a := numeric_iff_strict.mp (show Numeric f 0 0 from ⟨g,by rw [p];rfl⟩)
  unfold f at a
  rw [pole_pair] at a
  have v : (-1 : Surreal.{u}) ∈ (strict 0).L := (show (-1 : Surreal.{u}) < 0 from neg_lt_zero.mpr zero_lt_one)
  rw [← a] at v
  exact v

end Dissertation.Phase2.Cuesta
