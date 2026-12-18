import SurrealAnalysis.Ranks.P2SignProfiles
import SurrealAnalysis.Ranks.P2SignStep
import SurrealAnalysis.Ranks.P2SignConstants

/-! Addendum 9. Ordinal addition has the growth coordinate on the left.
Only the global supremum needs an unbounded marker. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Profiles
open Ordinal _root_.Order Dissertation.B060 Dissertation.SurdReview Ranks

variable (f : Unary.{u}) (a b d : Ordinal.{u})

def test := ∀ x, length x < phi b d → length (f x) < phi (a+b) d
def coordinate := sInf {c | test f c b d}
def profile : Rank.{u} := ⨆ g, (↑(coordinate f b g) : Rank.{u})

theorem least : IsLeast {c | test f c b d} (coordinate f b d) := by
  apply isLeast_csInf
  let A := {x : Surreal.{u} | length x < phi b d}
  letI : Small.{u} A := Dissertation.B025.stage_small A (phi b d) fun _ h => h
  let m := ⨆ x : A, length (f x.val)
  refine ⟨succ m,fun x hx => ?_⟩
  have h : length (f x) ≤ m := Ordinal.le_iSup (fun t : A => length (f t.val)) ⟨x,hx⟩
  exact (h.trans_lt (lt_succ m)).trans_le ((Ordinal.le_add_right _ _).trans
    ((index_bound _).trans ((phi_normal _).monotone (Ordinal.zero_le d))))

theorem local_iff : coordinate f b d ≤ a ↔ test f a b d := by
  refine ⟨fun h x hx => ?_,fun h => (least f b d).2 h⟩
  have t : test f (coordinate f b d) b d := (least f b d).1
  exact (t x hx).trans_le (phi_index_mono d (add_le_add_right h b))

theorem bound : profile f b ≤ ↑a ↔ ∀ g, test f a b g := by
  simp only [profile,iSup_le_iff,WithTop.coe_le_coe,local_iff]

def invariant := ∀ g, Preserves f (phi b g)

theorem zero : profile f b ≤ ↑(0 : Ordinal.{u}) ↔ invariant f b := by
  simp only [bound,test,zero_add,invariant,Preserves]

theorem upward (h : invariant f a) (l : a ≤ b) : invariant f b := by
  rcases l.eq_or_lt with rfl|lt
  · exact h
  intro g
  simpa only [phi_fixed lt] using h (phi b g)

theorem restrict (h : invariant f (a+b)) : profile f b ≤ ↑a :=
  (bound _ _ _).mpr fun g x hx => h g x (hx.trans_le (phi_index_mono g (Ordinal.le_add_left b a)))

theorem retest (h : profile f b ≤ ↑a) : invariant f (a+b+1) := by
  intro g
  have k : b < a+b+1 := (Ordinal.le_add_left b a).trans_lt (lt_succ _)
  have l : a+b < a+b+1 := lt_succ _
  simpa only [test,phi_fixed k,phi_fixed l,Preserves]
    using (bound _ _ _).mp h (phi (a+b+1) g)

theorem sharp : profile p.{u} 1 ≤ ↑(1 : Ordinal.{u}) ∧ ¬ invariant p.{u} (1+1) := by
  refine ⟨(bound _ _ _).mpr ?_,fun h => failed (h 0)⟩
  intro g x hx
  rcases (Ordinal.zero_le g).eq_or_lt with rfl|l
  · have h0 : Preserves p.{u} (phi 1 0) := by simpa only [zero_add] using initial.{u}
    exact (h0 x hx).trans_le (phi_index_mono 0 (Ordinal.le_add_left 1 1))
  exact subsequent g l x (hx.trans_le (phi_index_mono g (Ordinal.le_add_left 1 1)))

theorem cofinal (h : profile f b ≤ ↑a) : ∃ g ≥ d, coordinate f b g = 0 := by
  refine ⟨phi (a+b+1) d,(phi_normal _).le_apply,le_antisymm ((local_iff ..).mpr ?_) (Ordinal.zero_le _)⟩
  have k : b < a+b+1 := (Ordinal.le_add_left b a).trans_lt (lt_succ _)
  rw [test,zero_add,phi_fixed k]
  exact retest f a b h d

theorem constant : (∃ c, ∀ g, coordinate f b g = c) ↔ invariant f b := by
  rw [← zero, bound]
  constructor
  · rintro ⟨c,h⟩
    have m : profile f b ≤ ↑c := (bound ..).mpr fun g => (local_iff ..).mp (h g).le
    obtain ⟨g,_,hg⟩ := cofinal f c b 0 m
    exact fun t => (local_iff ..).mp ((h t).trans ((h g).symm.trans hg)).le
  exact fun h => ⟨0,fun g => le_antisymm ((local_iff ..).mpr (h g)) (Ordinal.zero_le _)⟩

theorem antitone : Antitone (profile f) := by
  intro i j l
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  generalize e : profile f i = r
  change WithTop Ordinal.{u} at r
  cases r with
  | top => exact le_top
  | coe c =>
    apply restrict
    intro g
    have k := lt.trans_le (Ordinal.le_add_left j c)
    simpa only [test,phi_fixed k,phi_fixed (add_lt_add_left lt c),Preserves]
      using (bound _ _ _).mp e.le (phi (c+j) g)

theorem original : PVR f d = ↑(coordinate f 1 d) := by
  apply rank_ext
  intro c
  rw [pvr_iff,WithTop.coe_le_coe,local_iff]
  rfl

theorem original_global : VR f = profile f 1 := by
  simp only [VR,profile,original]

theorem onset : BVR f ≤ ↑a ↔ profile f (a+1) ≤ ↑(0 : Ordinal.{u}) := by
  rw [uniform_iff,zero]; rfl

theorem maximum : (⨆ i : Set.Ici b, profile f i.val) = profile f b :=
  le_antisymm (iSup_le fun i => antitone f i.property)
    (le_iSup (fun i : Set.Ici b => profile f i.val) ⟨b,Set.mem_Ici.mpr le_rfl⟩)

theorem dichotomy : (∀ i, profile f i = ⊤) ∨
    ((∀ i, profile f i < ⊤) ∧ (⨅ i, profile f i) = ⊥) := by
  by_cases h : ∀ i, profile f i = ⊤
  · exact Or.inl h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp hi
  have t := retest f c i hc.ge
  refine Or.inr ⟨fun j => ?_,bot_unique ((iInf_le (profile f) (c+i+1)).trans ((zero ..).mpr t))⟩
  exact (restrict f (c+i+1) j (upward _ _ _ t (Ordinal.le_add_right _ _))).trans_lt
    (WithTop.coe_lt_top _)

theorem tower_step (h : profile f b ≤ ↑a) (n : ℕ) (x : Surreal.{u})
    (hx : length x < (phi (a+b))^[n] d) :
    length (f x) < (phi (a+b))^[n+1] d := by
  rw [Function.iterate_succ_apply']
  exact (bound ..).mp h _ x (hx.trans_le (phi_normal b).le_apply)

theorem tower (h : profile f b ≤ ↑a) :
    Preserves f (nfp (phi (a+b)) d) ∧
    IsLeast {t | d ≤ t ∧ phi (a+b) t = t} (nfp (phi (a+b)) d) := by
  refine ⟨fun x hx => ?_,⟨le_nfp _ _,(phi_normal _).nfp_fp _⟩,
    fun _ ht => nfp_le_fp (phi_normal _).monotone ht.1 ht.2.le⟩
  obtain ⟨n,hn⟩ := lt_nfp.mp hx
  exact lt_nfp.mpr ⟨n+1,tower_step _ _ _ _ h n x hn⟩


theorem threshold {r : Ordinal.{u}} (h : profile f b = ↑r) (l : a < r) :
    (∃ g, ¬test f a b g) ∧ ∀ t, ∃ g ≥ t, test f a b g := by
  constructor
  · by_contra! p
    exact l.not_le (WithTop.coe_le_coe.mp (h.ge.trans ((bound ..).mpr p)))
  intro t
  obtain ⟨g,e,z⟩ := cofinal f r b t h.le
  exact ⟨g,e,(local_iff ..).mp (z.trans_le (Ordinal.zero_le _))⟩

theorem epsilon_constant :
    let C : Unary.{u} := fun _ => toSurreal (eps 0)
    coordinate C 1 0 = 1 ∧ (∀ g > 0, coordinate C 1 g = 0) ∧ profile C 1 = 1 := by
  intro C
  have v : profile C 1 = 1 := (original_global C).symm.trans epsilon_case.2
  have t : (↑(coordinate C 1 0) : Rank.{u}) = ↑(1 : Ordinal.{u}) := by
    rw [← original,← constantVR,original_global,v,WithTop.coe_one]
  refine ⟨WithTop.coe_eq_coe.mp t,fun g hg => ?_,v⟩
  apply le_antisymm _ (Ordinal.zero_le _)
  rw [local_iff]
  intro x _
  rw [zero_add]
  exact (length_ordinal _).trans_lt ((phi_normal 1).strictMono hg)

def gate (x : Surreal.{u}) := if toSurreal 1 ≤ x then toSurreal (eps 0) else 0

theorem oscillation :
    coordinate gate.{u} 0 0 = 0 ∧ coordinate gate.{u} 1 0 = 1 ∧ coordinate gate.{u} 2 0 = 0 := by
  have l : eps (0 : Ordinal.{u}) < phi (1+1) 0 := by
    rw [one_add_one_eq_two]; exact eps_zero_lt_eps_one.trans eps_one_lt_H
  have m (x : Surreal.{u}) : length (gate x) < phi (1+1) 0 := by
    unfold gate
    split
    · exact (length_ordinal _).trans_lt l
    rw [length_zero]
    exact (phi_pos zero_lt_one 0).trans l
  refine ⟨le_antisymm ((local_iff ..).mpr ?_) (Ordinal.zero_le _),
    le_antisymm ((local_iff ..).mpr (fun x _ => m x)) (one_le_iff_pos.mpr ?_),
    le_antisymm ((local_iff ..).mpr ?_) (Ordinal.zero_le _)⟩
  · intro x hx
    simp only [phi_zero,opow_zero] at hx
    rw [gate,if_neg (lt_ordinal_of_length_lt hx).not_le,length_zero,zero_add,phi_zero]
    simp
  · apply lt_of_not_ge
    intro g
    have bad := (local_iff ..).mp g (toSurreal 1) ((length_ordinal _).trans_lt
      (one_lt_phi zero_lt_one 0))
    rw [gate,if_pos le_rfl,length_ordinal,zero_add] at bad
    exact lt_irrefl _ bad
  intro x _
  rw [zero_add,← one_add_one_eq_two]
  exact m x

theorem one_constant :
    let C : Unary.{u} := fun _ => toSurreal 1
    profile C 0 = 1 ∧ ∀ i ≥ 1, invariant C i := by
  intro C
  have h : invariant C 1 := fun g _ _ => (length_ordinal _).trans_lt (one_lt_phi zero_lt_one g)
  refine ⟨?_,fun i hi => upward _ _ _ h hi⟩
  have r : profile C 0 ≤ ↑(1 : Ordinal.{u}) := by
    apply restrict
    rwa [add_zero]
  have t : ¬ profile C 0 ≤ ↑(0 : Ordinal.{u}) := by
    intro u
    have k := (zero ..).mp u 0 0 (by simp)
    simp only [C,length_ordinal,phi_zero,opow_zero,lt_self_iff_false] at k
  exact le_antisymm r (by simpa only [zero_add,WithTop.coe_one] using (succ_iff 0 _).mpr t)

end Dissertation.Phase2.Signs.Profiles
