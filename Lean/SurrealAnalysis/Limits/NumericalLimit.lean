import SurrealAnalysis.Limits.GapLimits

/-! B029. The punctured domain is the union of the two open intervals.
A total function represents any extension of its values on this domain. -/
noncomputable section
universe u
namespace Dissertation.Limits
open Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview

variable {a b c l p q : Surreal.{u}} {f : Surreal.{u} → Surreal.{u}}
  {P Q : Surreal.{u} → Prop}

/-- Membership in the intersection of the two unions in the limit display.
The endpoints away from a are included in each inner intersection. -/
def Tails (b a c : Surreal.{u}) (P : Surreal.{u} → Prop) : Prop :=
  (∃ t, b < t ∧ t < a ∧ ∀ x, t ≤ x → x < a → P x) ∧
  (∃ t, a < t ∧ t < c ∧ ∀ x, a < x → x ≤ t → P x)

def EventuallyAt (a : Surreal.{u}) (P : Surreal.{u} → Prop) : Prop :=
  ∃ d > 0, ∀ x, Near a d x → P x

theorem tails_iff (ba : b < a) (ac : a < c) : Tails b a c P ↔ EventuallyAt a P := by
  constructor
  · rintro ⟨⟨s,_,sa,h⟩,⟨t,at',_,k⟩⟩
    refine ⟨min (a-s) (t-a),lt_min (sub_pos.mpr sa) (sub_pos.mpr at'),?_⟩
    intro x hx
    obtain ⟨u,v⟩ := lt_min_iff.mp hx.2
    rcases (abs_sub_pos.mp hx.1).lt_or_lt with w|w
    · exact h x (by have := (abs_sub_lt_iff.mp u).2; linarith) w
    · exact k x w (by have := (abs_sub_lt_iff.mp v).1; linarith)
  · rintro ⟨d,hd,h⟩
    obtain ⟨s,hs,sa⟩ := dense (max_lt ba (sub_lt_self a hd))
    obtain ⟨t,at',ht⟩ := dense (lt_min ac (lt_add_of_pos_right a hd))
    obtain ⟨bs,ds⟩ := max_lt_iff.mp hs
    obtain ⟨tc,td⟩ := lt_min_iff.mp ht
    refine ⟨⟨s,bs,sa,fun x sx xa => h x ⟨abs_sub_pos.mpr xa.ne,?_⟩⟩,
      ⟨t,at',tc,fun x ax xt => h x ⟨abs_sub_pos.mpr ax.ne',?_⟩⟩⟩
    · rw [abs_sub_lt_iff]; constructor <;> linarith
    · rw [abs_sub_lt_iff]; constructor <;> linarith

theorem EventuallyAt.both (h : EventuallyAt a P) (k : EventuallyAt a Q) :
    EventuallyAt a (fun x => P x ∧ Q x) := by
  obtain ⟨d,hd,u⟩ := h
  obtain ⟨e,he,v⟩ := k
  refine ⟨min d e,lt_min hd he,fun x hx => ?_⟩
  obtain ⟨m,n⟩ := lt_min_iff.mp hx.2
  exact ⟨u x ⟨hx.1,m⟩,v x ⟨hx.1,n⟩⟩

theorem EventuallyAt.realized (h : EventuallyAt a P) : ∃ x, P x := by
  obtain ⟨d,hd,k⟩ := h
  obtain ⟨x,hx⟩ := near_nonempty a hd
  exact ⟨x,k x hx⟩

def Lower (f : Surreal.{u} → Surreal.{u}) (a p : Surreal.{u}) :=
  EventuallyAt a (fun x => p < f x)
def Upper (f : Surreal.{u} → Surreal.{u}) (a q : Surreal.{u}) :=
  EventuallyAt a (fun x => f x < q)

theorem cross (hp : Lower f a p) (hq : Upper f a q) : p < q := by
  obtain ⟨x,h,k⟩ := (EventuallyAt.both hp hq).realized
  exact h.trans k

/-- The failed lower estimate supplies witnesses in either half of the domain.
Every eventual lower bound is then at most l - ε. -/
theorem lower_failure {ε : Surreal.{u}}
    (h : ¬ EventuallyAt a (fun x => -ε < f x - l)) :
    (∀ d > 0, ∃ x, Near a d x ∧ f x ≤ l - ε) ∧
    (∀ m, Lower f a m → m ≤ l - ε) := by
  unfold EventuallyAt at h
  push_neg at h
  have bad : ∀ d > 0, ∃ x, Near a d x ∧ f x ≤ l - ε := by
    intro d hd
    obtain ⟨x,hx,u⟩ := h d hd
    exact ⟨x,hx,by linarith⟩
  refine ⟨bad,?_⟩
  rintro m ⟨d,hd,v⟩
  obtain ⟨x,hx,u⟩ := bad d hd
  exact (v x hx).le.trans u

/-- Write the strict side below a supremum by existence of a larger member,
and dually above an infimum. This avoids arithmetic on completion points. -/
def pair (f : Surreal.{u} → Surreal.{u}) (a : Surreal.{u}) : Sides.{u} :=
  ⟨{p | ∃ m, p < m ∧ Lower f a m}, {q | ∃ s, s < q ∧ Upper f a s}⟩

def intervalPair (f : Surreal.{u} → Surreal.{u}) (b a c : Surreal.{u}) : Sides.{u} :=
  ⟨{p | ∃ m, p < m ∧ Tails b a c (fun x => m < f x)},
   {q | ∃ s, s < q ∧ Tails b a c (fun x => f x < s)}⟩

theorem interval_pair (ba : b < a) (ac : a < c) :
    intervalPair f b a c = pair f a := by
  unfold intervalPair pair Lower Upper
  simp only [tails_iff ba ac]

theorem pair_sep (f : Surreal.{u} → Surreal.{u}) (a : Surreal.{u}) :
    Separated (pair f a) := by
  rintro p ⟨m,pm,hm⟩ q ⟨s,sq,hs⟩
  exact pm.trans ((cross hm hs).trans sq)

/-- The B025 projection must return l AND the pair must be invariant. -/
def Numeric (f : Surreal.{u} → Surreal.{u}) (a l : Surreal.{u}) :=
  pair f a = analyticSides (pair f a) (pair_sep f a) ∧
    analytic (N (pair f a) (pair_sep f a)) = .num l

theorem numeric_iff_strict : Numeric f a l ↔ pair f a = strict l := by
  constructor
  · rintro ⟨h,k⟩
    unfold analyticSides at h
    rwa [k] at h
  · intro h
    have val := (num_iff (pair_sep f a) (x := l)).mpr (h.symm ▸ strict_value l)
    unfold Numeric analyticSides
    rw [val]
    exact ⟨h,rfl⟩

def PuncturedLimit (f : Surreal.{u} → Surreal.{u}) (a l : Surreal.{u}) :=
  ∀ ε > 0, EventuallyAt a (fun x => |f x - l| < ε)

/-- Strict lower/upper tests. Equality with l is allowed among the
eventual bounds themselves, so equality of the raw tails is not required. -/
theorem deltaep : Numeric f a l ↔ PuncturedLimit f a l := by
  rw [numeric_iff_strict]
  constructor
  · intro h ε he
    have left : l - ε ∈ (pair f a).L := by rw [h]; exact sub_lt_self l he
    have right : l + ε ∈ (pair f a).R := by rw [h]; exact lt_add_of_pos_right l he
    obtain ⟨m,hm,low⟩ := left
    obtain ⟨s,hs,high⟩ := right
    obtain ⟨d,hd,w⟩ := EventuallyAt.both low high
    refine ⟨d,hd,fun x hx => ?_⟩
    obtain ⟨u,v⟩ := w x hx
    rw [abs_sub_lt_iff]; constructor <;> linarith
  · intro h
    have low (m) (hm : m < l) : Lower f a m := by
      obtain ⟨d,hd,k⟩ := h (l-m) (sub_pos.mpr hm)
      refine ⟨d,hd,fun x hx => ?_⟩
      have := (abs_sub_lt_iff.mp (k x hx)).2
      linarith
    have high (s) (hs : l < s) : Upper f a s := by
      obtain ⟨d,hd,k⟩ := h (s-l) (sub_pos.mpr hs)
      refine ⟨d,hd,fun x hx => ?_⟩
      have := (abs_sub_lt_iff.mp (k x hx)).1
      linarith
    apply sides_ext
    · intro p
      change (∃ m, p < m ∧ Lower f a m) ↔ p < l
      constructor
      · rintro ⟨m,pm,hm⟩
        by_contra! lp
        exact lt_irrefl m (cross hm (high m (lp.trans_lt pm)))
      · intro pl
        obtain ⟨m,pm,ml⟩ := dense pl
        exact ⟨m,pm,low m ml⟩
    · intro q
      change (∃ s, s < q ∧ Upper f a s) ↔ l < q
      constructor
      · rintro ⟨s,sq,hs⟩
        by_contra! ql
        exact lt_irrefl s (cross (low s (sq.trans_le ql)) hs)
      · intro lq
        obtain ⟨s,ls,sq⟩ := dense lq
        exact ⟨s,sq,high s ls⟩

theorem interval_deltaep (ba : b < a) (ac : a < c) :
    (∃ h : Separated (intervalPair f b a c),
      intervalPair f b a c = analyticSides (intervalPair f b a c) h ∧
      analytic (N (intervalPair f b a c) h) = .num l) ↔
    PuncturedLimit f a l := by
  rw [interval_pair ba ac,← deltaep]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨pair_sep f a,h⟩⟩

/-- Any two extensions agreeing on the punctured interval give the same test. -/
theorem local_numeric {g : Surreal.{u} → Surreal.{u}} (ba : b < a) (ac : a < c)
    (eq : ∀ x, b < x → x < c → x ≠ a → f x = g x) (h : Numeric f a l) :
    Numeric g a l := by
  apply deltaep.mpr
  intro ε he
  obtain ⟨d,hd,u⟩ := deltaep.mp h ε he
  refine ⟨min d (min (a-b) (c-a)),lt_min hd (lt_min (sub_pos.mpr ba) (sub_pos.mpr ac)),?_⟩
  intro x hx
  obtain ⟨dx,bd⟩ := lt_min_iff.mp hx.2
  obtain ⟨v,w⟩ := lt_min_iff.mp bd
  have bx := (abs_sub_lt_iff.mp v).2
  have xc := (abs_sub_lt_iff.mp w).1
  rw [← eq x (by linarith) (by linarith) (abs_sub_pos.mp hx.1)]
  exact u x ⟨hx.1,dx⟩
end Dissertation.Limits
