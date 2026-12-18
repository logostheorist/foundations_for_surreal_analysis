import SurrealAnalysis.Limits.P2CuestaApproach

/-! §2.4.3. Set-indexed interval opens, unrestricted order opens,
relative continuity and the two sides of the infinity gap. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B025 Dissertation.CutReview
variable {U V X : Set Surreal.{u}} {a b s t x : Surreal.{u}}

def RSSOpen (U : Set Surreal.{u}) : Prop :=
  ∃ I : Type u, ∃ l : I → WithBot Surreal.{u}, ∃ r : I → WithTop Surreal.{u},
    ∀ x, x ∈ U ↔ ∃ i, l i < x ∧ ↑x < r i

def LocalOpen (U : Set Surreal.{u}) : Prop :=
  ∀ x ∈ U, ∃ a b, a < x ∧ x < b ∧ Set.Ioo a b ⊆ U

def OpenIn (T : Set Surreal.{u} → Prop) (X U : Set Surreal.{u}) :=
  ∃ V, T V ∧ X ∩ V = U

def ContinuousOn (T : Set Surreal.{u} → Prop) (f : Surreal.{u} → Surreal.{u})
    (X : Set Surreal.{u}) := ∀ U, T U → OpenIn T X (X ∩ (f ⁻¹' U))

theorem rss_empty : RSSOpen (∅ : Set Surreal.{u}) :=
  ⟨PEmpty,PEmpty.elim,PEmpty.elim,fun _ => ⟨fun h => False.elim h,fun ⟨i,_⟩ => i.elim⟩⟩

theorem rss_univ : RSSOpen (Set.univ : Set Surreal.{u}) :=
  ⟨PUnit,fun _ => ⊥,fun _ => ⊤,
    fun _ => ⟨fun _ => ⟨PUnit.unit,WithBot.bot_lt_coe _,WithTop.coe_lt_top _⟩,fun _ => trivial⟩⟩

theorem rss_below (a : Surreal.{u}) : RSSOpen (Set.Iio a) :=
  ⟨PUnit,fun _ => ⊥,fun _ => ↑a,fun _ =>
    ⟨fun h => ⟨PUnit.unit,WithBot.bot_lt_coe _,WithTop.coe_lt_coe.mpr h⟩,
     fun ⟨_,_,h⟩ => WithTop.coe_lt_coe.mp h⟩⟩

theorem rss_above (a : Surreal.{u}) : RSSOpen (Set.Ioi a) :=
  ⟨PUnit,fun _ => ↑a,fun _ => ⊤,fun _ =>
    ⟨fun h => ⟨PUnit.unit,WithBot.coe_lt_coe.mpr h,WithTop.coe_lt_top _⟩,
     fun ⟨_,h,_⟩ => WithBot.coe_lt_coe.mp h⟩⟩

theorem RSSOpen.inter (h : RSSOpen U) (k : RSSOpen V) : RSSOpen (U ∩ V) := by
  obtain ⟨I,l,r,f⟩ := h
  obtain ⟨J,m,s,g⟩ := k
  refine ⟨I × J, fun p => max (l p.1) (m p.2), fun p => min (r p.1) (s p.2),fun x => ?_⟩
  rw [Set.mem_inter_iff,f,g]
  constructor
  · rintro ⟨⟨i,a,b⟩,⟨j,c,d⟩⟩
    exact ⟨(i,j),max_lt a c,lt_min b d⟩
  · rintro ⟨⟨i,j⟩,a,b⟩
    obtain ⟨p,q⟩ := max_lt_iff.mp a
    obtain ⟨v,w⟩ := lt_min_iff.mp b
    exact ⟨⟨i,p,v⟩,⟨j,q,w⟩⟩

theorem rss_iUnion {I : Type u} (A : I → Set Surreal.{u}) (h : ∀ i, RSSOpen (A i)) :
    RSSOpen (⋃ i, A i) := by
  unfold RSSOpen at h
  choose J l r k using h
  refine ⟨Σ i,J i,fun p => l p.1 p.2,fun p => r p.1 p.2,fun x => ?_⟩
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨j,p,q⟩ := (k i x).mp t
    exact ⟨⟨i,j⟩,p,q⟩
  · rintro ⟨⟨i,j⟩,p,q⟩
    exact ⟨i,(k i x).mpr ⟨j,p,q⟩⟩

theorem RSSOpen.local_open (h : RSSOpen U) : LocalOpen U := by
  obtain ⟨I,l,r,k⟩ := h
  intro x hx
  obtain ⟨i,a,b⟩ := (k x).mp hx
  have v : ∃ s : Surreal.{u}, s < x ∧ l i ≤ s := by
    cases e : l i using WithBot.recBotCoe with
    | bot => exact ⟨_,sub_lt_self _ zero_lt_one,bot_le⟩
    | coe s => exact ⟨s,WithBot.coe_lt_coe.mp (e ▸ a),le_rfl⟩
  have w : ∃ t : Surreal.{u}, x < t ∧ (t : WithTop _) ≤ r i := by
    cases e : r i using WithTop.recTopCoe with
    | top => exact ⟨_,lt_add_one x,le_top⟩
    | coe t => exact ⟨t,WithTop.coe_lt_coe.mp (e ▸ b),le_rfl⟩
  obtain ⟨s,hs,f⟩ := v
  obtain ⟨t,ht,g⟩ := w
  exact ⟨s,t,hs,ht,fun y hy => (k y).mpr ⟨i,
    f.trans_lt (WithBot.coe_lt_coe.mpr hy.1),(WithTop.coe_lt_coe.mpr hy.2).trans_le g⟩⟩

theorem rss_infinity_lower : RSSOpen infinityCut.{u}.L := by
  refine ⟨ULift.{u} ℕ,fun _ => ⊥,fun n => ↑(n.down : Surreal.{u}),fun x => ?_⟩
  constructor
  · rintro ⟨n,h⟩
    exact ⟨⟨n+1⟩,WithBot.bot_lt_coe _,WithTop.coe_lt_coe.mpr
      (h.trans_lt (by rw [Nat.cast_succ]; exact lt_add_one _))⟩
  · rintro ⟨n,_,h⟩
    exact ⟨n.down,(WithTop.coe_lt_coe.mp h).le⟩

theorem local_infinity_upper : LocalOpen infinityCut.{u}.R := by
  intro x hx
  refine ⟨x-1,x+1,sub_lt_self _ zero_lt_one,lt_add_one _,fun y hy n => ?_⟩
  exact lt_trans (by rw [lt_sub_iff_add_lt,← Nat.cast_succ]; exact hx _) hy.1

theorem rss_infinity_upper : ¬ RSSOpen infinityCut.{u}.R := by
  rintro ⟨I,l,r,k⟩
  let J := {i : I // ∃ t : Surreal.{u}, l i < t ∧ ↑t < r i}
  have endpoint (i : J) : ∃ a : Surreal.{u}, l i = ↑a ∧ a ∈ infinityCut.R := by
    obtain ⟨x,p,q⟩ := i.property
    have h : x ∈ infinityCut.R := (k x).mpr ⟨i,p,q⟩
    have b (n : ℕ) : ((n : Surreal.{u}) : WithBot _) ≤ l i := by
      apply le_of_not_gt
      intro v
      have t := (k n).mpr ⟨i,v,(WithTop.coe_lt_coe.mpr (h n)).trans q⟩
      exact (t n).false
    obtain ⟨a,m,_⟩ := WithBot.coe_le_iff.mp (b 0)
    refine ⟨a,m,fun n => ?_⟩
    have v := b (n+1)
    rw [m,WithBot.coe_le_coe,Nat.cast_succ] at v
    exact (lt_add_one _).trans_le v
  choose a ha hp using endpoint
  obtain ⟨t,p,q⟩ := interpolate (fun n : ULift.{u} ℕ => (n.down : Surreal.{u})) a
    (fun n i => hp i n.down)
  obtain ⟨i,u,v⟩ := (k t).mp (fun n => p ⟨n⟩)
  let j : J := ⟨i,t,u,v⟩
  exact (q j).asymm (WithBot.coe_lt_coe.mp ((ha j).symm.trans_lt u))

theorem omega_square_open_failure {T : Set Surreal.{u} → Prop}
    (inc : ∀ U, T U → LocalOpen U) (p : T infinityCut.L) :
    ¬ ContinuousOn T omegaSquare (Set.Icc 0 1) := by
  intro h
  obtain ⟨V,hV,e⟩ := h _ p
  rw [omega_square_fiber] at e
  have v : (0 : Surreal.{u}) ∈ V := by
    have b : (0 : Surreal.{u}) ∈ Set.Icc (0 : Surreal.{u}) 1 ∩ V := by rw [e]; simp
    exact b.2
  obtain ⟨a,b,l,r,g⟩ := inc _ hV _ v
  obtain ⟨x,m,t⟩ := dense (lt_min r zero_lt_one)
  obtain ⟨j,k⟩ := lt_min_iff.mp t
  have u : x ∈ Set.Icc (0 : Surreal.{u}) 1 ∩ V := ⟨⟨m.le,k.le⟩,g ⟨l.trans m,j⟩⟩
  rw [e] at u
  exact m.ne' u.2

theorem omega_square_topologies :
    ¬ ContinuousOn RSSOpen omegaSquare (Set.Icc (0 : Surreal.{u}) 1) ∧
    ¬ ContinuousOn LocalOpen omegaSquare (Set.Icc (0 : Surreal.{u}) 1) :=
  ⟨omega_square_open_failure (fun _ h => h.local_open) rss_infinity_lower,
    omega_square_open_failure (fun _ h => h) rss_infinity_lower.local_open⟩

end Dissertation.Phase2.Cuesta
