import SurrealAnalysis.Nested.P2ScaleRank

/-! Convexity of the nested extension classes. For the positive level,
subtract the common head. The leading scale of an intermediate remainder
lies between the two leading scales (in reverse order for negative tails). -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested
open Scale (coeff active)
open scoped Classical
variable {x y z t : Surreal.{u}} {e d b : Scale.{u}} {r : ℝ} {L : Scale.{u} → Surreal.{u}}

def Interior {α : Type*} [LE α] (x y z : α) := x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x

theorem swap {α : Type*} [LE α] {x y z : α} (h : Interior x y z) : Interior y x z := Or.symm h

theorem same_side {α : Type*} [LinearOrder α] [Zero α] {x y t : α}
    (nx : x ≠ 0) (ny : y ≠ 0) (s : 0 < x ↔ 0 < y) (m : Interior x y t) :
    t ≠ 0 ∧ (0 < t ↔ 0 < y) := by
  by_cases a : 0 < y
  · have k : 0 < t := m.elim (fun h => (s.mpr a).trans_le h.1) (fun h => a.trans_le h.1)
    exact ⟨k.ne',iff_of_true k a⟩
  have k : t < 0 := m.elim (fun h => h.2.trans_lt ((le_of_not_gt a).lt_of_ne ny))
    (fun h => h.2.trans_lt ((le_of_not_gt (mt s.mp a)).lt_of_ne nx))
  exact ⟨k.ne,iff_of_false (not_lt_of_ge k.le) a⟩

def Leads (x : Surreal.{u}) (e : Scale.{u}) :=
  coeff x e ≠ 0 ∧ ∀ d : Scale.{u}, e.val < d.val → coeff x d = 0

theorem Leads.ne (h : Leads x e) : x ≠ 0 :=
  fun p => h.1 (p.symm ▸ coeff_zero e)

theorem Leads.sign (h : Leads x e) : 0 < x ↔ 0 < coeff x e :=
  leading_sign h.1 h.2

theorem lead_sub (h : e.weak.trunc x = z) (ne : coeff x e ≠ 0) :
    Leads (x-z) e ∧ coeff (x-z) e = coeff x e := by
  subst z
  have k : coeff (x-e.weak.trunc x) e = coeff x e := by
    rw [coeff_sub,Scale.weak_coeff,if_neg (lt_irrefl _),sub_zero]
  exact ⟨⟨k.symm ▸ ne,fun d l => by rw [coeff_sub,Scale.weak_coeff,if_pos l,sub_self]⟩,k⟩

theorem leads_mono (a : Leads x d) (c : Leads y e) (u : x ≤ y) (p : 0 < x) :
    d.val ≤ e.val := by
  by_contra! l
  have h := monotone_coeff (e := d) (fun f m =>
    (a.2 f m).trans (c.2 f (l.trans m)).symm) u
  rw [c.2 d l] at h
  exact (a.sign.mp p).not_le h

theorem leads_anti (a : Leads x d) (c : Leads y e) (u : x ≤ y) (p : y < 0) :
    e.val ≤ d.val := by
  by_contra! l
  have h := monotone_coeff (e := e) (fun f m =>
    (a.2 f (l.trans m)).trans (c.2 f m).symm) u
  rw [a.2 e l] at h
  exact p.asymm (c.sign.mpr (h.lt_of_ne c.1.symm))

theorem ordered_leads (a : Leads x d) (c : Leads y e) (g : Leads t b)
    (u : x ≤ t) (v : t ≤ y) (s : 0 < x ↔ 0 < y) : Interior d.val e.val b.val := by
  by_cases l : 0 < y
  · exact Or.inl ⟨leads_mono a g u (s.mpr l),leads_mono g c v ((s.mpr l).trans_le u)⟩
  have q := (le_of_not_gt l).lt_of_ne c.ne
  exact Or.inr ⟨leads_anti g c v q,leads_anti a g u (v.trans_lt q)⟩

theorem higher_intermediate (a : Higher z d) (c : Higher z e)
    (h : Interior d.val e.val b.val) : Higher z b :=
  fun f hf => h.elim (fun v => v.2.trans_lt (c f hf)) (fun v => v.2.trans_lt (a f hf))

theorem head_of_remainder (a : Higher z b) (k : Leads (t-z) b) :
    b.weak.trunc t = z ∧ coeff (t-z) b = coeff t b := by
  have q (d : Scale.{u}) (l : ¬b.val < d.val) : coeff z d = 0 :=
    not_ne_iff.mp fun n => l (a _ (d.nonzero_iff.mp n))
  refine ⟨Scale.coeff_injective ?_,by rw [coeff_sub,q _ (lt_irrefl _),sub_zero]⟩
  funext d
  rw [Scale.weak_coeff]
  split
  next l =>
    have w := k.2 _ l
    rwa [coeff_sub,sub_eq_zero] at w
  next l => exact (q _ l).symm

theorem interior_pivot (h : Pivot x y d e r) (ne : r ≠ 0) (m : Interior x y t) :
    ∃ b : Scale.{u}, Interior d.val e.val b.val ∧ coeff t b ≠ 0 ∧
      Pivot x t d b (coeff t b) := by
  obtain ⟨hz,hx,k,hy⟩ := h
  let z := e.weak.trunc y
  obtain ⟨a,l⟩ := lead_sub hz (show coeff x d ≠ 0 by rw [hx];exact sign_ne _)
  obtain ⟨c,n⟩ := lead_sub (show e.weak.trunc y = z from rfl) (show coeff y e ≠ 0 by rwa [hy])
  have s : 0 < x-z ↔ 0 < y-z := by
    rw [a.sign,c.sign,l,n,hx,hy,sgn]
    split <;> simp [*]
  have t' : Interior (x-z) (y-z) (t-z) :=
    m.imp (fun p => ⟨sub_le_sub_right p.1 _,sub_le_sub_right p.2 _⟩)
      (fun p => ⟨sub_le_sub_right p.1 _,sub_le_sub_right p.2 _⟩)
  obtain ⟨p,q⟩ := same_side a.ne c.ne s t'
  obtain ⟨b,hb,u,_⟩ := Scale.first_nonzero p
  have g : Leads (t-z) b := ⟨hb,u⟩
  have v := t'.elim (fun h => ordered_leads a c g h.1 h.2 s)
    (fun h => swap (ordered_leads c a g h.1 h.2 s.symm))
  have w := higher_intermediate (show Higher (e.weak.trunc y) d from hz ▸ head_higher x d) (head_higher y e) v
  obtain ⟨f,j⟩ := head_of_remainder w g
  have eq : 0 < coeff t b ↔ 0 < r := by
    rw [← j,← g.sign,q,c.sign,n,hy]
  exact ⟨b,v,j ▸ hb,hz.trans f.symm,hx.trans (by simp only [sgn,eq]),k,rfl⟩

variable {E : Surreal.{u} → Surreal.{u}}

theorem log_interior (p : ExpData E) (h : Interior d.val e.val b.val) :
    Interior (p.logScale d) (p.logScale e) (p.logScale b) := by
  have l (u v : Scale.{u}) (q : u.val ≤ v.val) : p.logScale u ≤ p.logScale v :=
    p.increasing.le_iff_le.mp (by rwa [p.exp_log,p.exp_log])
  exact h.imp (fun k => ⟨l _ _ k.1,l _ _ k.2⟩) (fun k => ⟨l _ _ k.1,l _ _ k.2⟩)

theorem level_convex (p : ExpData E) {n : ℕ} (h : level p.logScale n x y) (m : Interior x y t) :
    level p.logScale n x t := by
  induction n generalizing x y t with
  | zero =>
    change Truncation x y at h
    exact m.elim (fun k => (convex x).out (refl x) h k) (fun k => (convex x).out h (refl x) k)
  | succ n ih =>
    obtain ⟨d,e,r,a,b,ne,w,c⟩ := h
    obtain ⟨g,v,u,k⟩ := interior_pivot (pivot_iff.mpr w) ne m
    have f := log_interior p v
    have j := (same_side a.2 b.2 (related_sign ⟨n,c⟩ a.2) f).1
    exact ⟨d,g,_,a,⟨p.log_pure _,j⟩,u,pivot_iff.mp k,ih c f⟩

theorem related_convex (p : ExpData E) (x : Surreal.{u}) :
    Set.OrdConnected {y | related p.logScale x y} := by
  constructor
  rintro y ⟨n,h⟩ z ⟨k,a⟩ t ⟨l,r⟩
  rcases le_total x t with b|b
  · exact ⟨k,level_convex p a (Or.inl ⟨b,r⟩)⟩
  · exact ⟨n,level_convex p h (Or.inr ⟨l,b⟩)⟩

end Dissertation.Phase2.Truncations
