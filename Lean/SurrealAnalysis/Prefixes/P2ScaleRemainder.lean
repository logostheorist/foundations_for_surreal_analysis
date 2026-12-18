import SurrealAnalysis.Prefixes.P2Weights

/-! Addendum 13, coefficient lifting. Exact order types before taking the surd. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}

theorem low_mass (D : Scale.{u}) : mass (length D.val) (low D) = W D := by
  refine le_antisymm ?_ (leading_le_self _)
  apply cofinalBound (head_principal _)
  rintro _ _ ⟨t,u,rfl⟩
  rcases u.nn.eq_or_lt with h|h
  · rw [← h,length_zero]
    exact ⟨fun _ => False,fun i hi => (hi.not_le (Ordinal.zero_le i)).elim,
      (nullmass _ _ (fun _ _ => id)).trans_lt (wpos D)⟩
  obtain ⟨d,a,b⟩ := exists_scale h.ne'
  have dp := d.simplest h a b
  have l : d.val < D.val := lt_of_not_ge fun w =>
    u.tiny ((posDom D.pos.le w).trans b)
  have pr := chain_prefix dp u.1
  obtain ⟨n,hn⟩ := a
  rw [abs_of_pos h,abs_of_pos d.pos] at hn
  have lt : t < ((n+1:ℕ):Surreal.{u})*d.val := by rw [Nat.cast_succ,add_mul,one_mul]; linarith [d.pos]
  have ll := (lowerDay u.1 (nat_prefix pr D.pos (smaller l) (n+1)) u.2
    (tinyLower (shorter pr l.ne) l (n+1))).mpr lt
  exact ⟨_,fun _ k s => ⟨s,k.trans ll⟩,(lowBound pr l n).trans_lt (wStrict pr l)⟩

theorem interval_mass (h : x ≼ y) : length x + mass (length y) (span x y) = length y := by
  have add := Ordinal.add_sub_cancel_of_le (show length x ≤ length y from h.1)
  suffices mass (length y) (span x y) = length y - length x by rw [this,add]
  apply le_antisymm
  · apply ranked (f := fun i => i - length x)
    · intro i l p
      apply (add_lt_add_iff_left (length x)).mp
      rwa [add,Ordinal.add_sub_cancel_of_le p.1]
    intro i j l _ p q
    apply (add_lt_add_iff_left (length x)).mp
    rwa [Ordinal.add_sub_cancel_of_le p.1,Ordinal.add_sub_cancel_of_le q.1]
  rw [← mass_all (length y - length x)]
  apply embed (fun i j => length x + i = j)
  · intro i hi _
    have l := (add_lt_add_left hi (length x)).trans_eq add
    exact ⟨_,l,⟨le_add_right _ _,l⟩,rfl⟩
  rintro i _ j _ h rfl rfl
  exact add_lt_add_left h _

theorem cost_le (p : x ≼ y) (h : Dom d.val (y-x)) (k : Dom (y-x) d.val) :
    length x + W d ≤ length y :=
  (add_le_add_left ((slotCost p h k le_rfl).trans (leading_le_self _)) _).trans_eq (interval_mass p)

theorem diff_dom (h : 0 ≤ x) (l : x < y) (tiny : ¬ Dom y x) :
    Dom y (y-x) ∧ Dom (y-x) y := by
  refine ⟨⟨2,?_⟩,posDom (sub_pos.mpr l).le (sub_le_self _ h)⟩
  rw [abs_of_pos (h.trans_lt l),abs_of_pos (sub_pos.mpr l),Nat.cast_ofNat]
  have lt : (2:Surreal.{u})*x < y := by
    by_contra! k
    exact tiny ⟨2,by rwa [abs_of_pos (h.trans_lt l),abs_of_nonneg h,Nat.cast_ofNat]⟩
  linarith


/-- An earlier upper prefix must have at least the weight of all
the lower prefixes already seen. -/
theorem upper_weight (p : y ≼ d.val) (l : d.val < y)
    (a : Dom y e.val) (b : Dom e.val y)
    (before : ∀ t, Slot d t → length t < length y) : W d ≤ W e := by
  have pos := d.pos.trans l
  have ey := e.simplest pos a b
  have lt : d.val < e.val := lt_of_not_ge fun h =>
    (shorter p l.ne').not_le (d.first _ pos (a.trans (posDom e.pos.le h)) (posDom d.pos.le l.le))
  apply wmono
  rintro _ _ ⟨t,s,rfl⟩
  have ty := common_prefix s.1 p (before t s).le
  suffices q : t ≼ e.val from ⟨shorter q (s.2.trans lt).ne,t,⟨q,s.2.trans lt⟩,rfl⟩
  rcases s.nn.eq_or_lt with h|h
  · rw [← h]
    exact (slotZero e).1
  obtain ⟨g,u,v⟩ := exists_scale h.ne'
  have gt := g.simplest h u v
  have gd := chain_prefix gt s.1
  have gl : g.val < d.val := lt_of_not_ge fun w => s.tiny ((posDom d.pos.le w).trans v)
  have ge := (no_foreign (chain_prefix gt ty) pos a b
    (fun r => (gl.trans lt).ne (congrArg Scale.val r))).1
  obtain ⟨n,hn⟩ := u
  rw [abs_of_pos h,abs_of_pos g.pos] at hn
  have tn : t < ((n+1:ℕ):Surreal.{u})*g.val := by rw [Nat.cast_succ,add_mul,one_mul]; linarith [g.pos]
  have ng := nat_prefix ge e.pos (smaller (gl.trans lt)) (n+1)
  have ll := (lowerDay ty (chain_prefix ng ey) (s.2.trans l)
    ((tinyLower (shorter gd gl.ne) gl (n+1)).trans l)).mpr tn
  exact common_prefix ty ey (ll.le.trans ng.1)

theorem suffix_cost (d : Scale.{u}) {i} (hi : i < length d.val) :
    i + W d ≤ length d.val := by
  by_cases h : ∃ t, Slot d t ∧ i ≤ length t
  · obtain ⟨t,s,r⟩ := h
    have q := diff_dom s.nn s.2 s.tiny
    exact (add_le_add r (le_refl (W d))).trans (cost_le s.1 q.1 q.2)
  push_neg at h
  obtain ⟨y,hy,p⟩ := day d.val hi.le
  have l : d.val < y := lt_of_not_ge fun w =>
    (h y ⟨p,w.lt_of_ne (fun eq => hi.ne (hy.symm.trans (congrArg length eq)))⟩).ne hy
  obtain ⟨e,a,b⟩ := exists_scale (d.pos.trans l).ne'
  have w := upper_weight p l a b (by rwa [hy])
  have q := diff_dom d.pos.le l (fun g => (shorter p l.ne').not_le
    (d.first _ (d.pos.trans l) g (posDom d.pos.le l.le)))
  have t := cost_le (reverse_prefix p) (d := e)
    (by rw [neg_sub_neg]; exact b.trans q.1)
    (by rw [neg_sub_neg]; exact q.2.trans a)
  rw [length_neg,length_neg,hy] at t
  exact (add_le_add_left w _).trans t

theorem scale_divisible (d : Scale.{u}) : W d ∣ length d.val := by
  apply Ordinal.dvd_of_mod_eq_zero
  by_contra h
  have q := div_add_mod (length d.val) (W d)
  have l := (lt_add_of_pos_right _ (Ordinal.pos_iff_ne_zero.mpr h)).trans_eq q
  exact ((add_lt_add_left (Ordinal.mod_lt _ (wpos d).ne') _).trans_le (suffix_cost d l)).ne q

end Dissertation.Phase2.PureLengths
