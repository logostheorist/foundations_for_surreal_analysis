import SurrealAnalysis.Limits.P2CuestaConnected

/-! §2.4.3. Connected images and intermediate values for the RSS convention. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B025
variable {X : Set Surreal.{u}} {f : Surreal.{u} → Surreal.{u}} {a b s t x y : Surreal.{u}}

theorem connected_image {T : Set Surreal.{u} → Prop}
    (h : Connected T X) (g : ContinuousOn T f X) : Connected T (f '' X) := by
  rintro U V u v p _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ w r
  obtain ⟨A,o,i⟩ := g _ u
  obtain ⟨B,q,j⟩ := g _ v
  have a (z) (hz : z ∈ X) : z ∈ A ↔ f z ∈ U := by
    have k := Set.ext_iff.mp i z
    simpa only [Set.mem_inter_iff,hz,true_and,Set.mem_preimage] using k
  have b (z) (hz : z ∈ X) : z ∈ B ↔ f z ∈ V := by
    have k := Set.ext_iff.mp j z
    simpa only [Set.mem_inter_iff,hz,true_and,Set.mem_preimage] using k
  exact h A B o q (fun z hz => by rw [a z hz,b z hz,p _ ⟨z,hz,rfl⟩]) s hs t ht
    ((a s hs).mpr w) ((b t ht).mpr r)

theorem rss_convex (h : Connected RSSOpen X) : X.OrdConnected := by
  constructor
  intro s hs t ht x hx
  by_contra k
  have l := hx.1.lt_of_ne fun e => k (e ▸ hs)
  have r := hx.2.lt_of_ne fun e => k (e.symm ▸ ht)
  apply h _ _ (rss_below x) (rss_above x) _ s hs t ht l r
  intro y hy
  change y < x ↔ ¬ x < y
  exact ⟨fun w => w.asymm,fun w => (le_of_not_gt w).lt_of_ne fun e => k (e ▸ hy)⟩

theorem rss_connected_iff : Connected RSSOpen X ↔ X.OrdConnected := ⟨rss_convex,rss_connected⟩

theorem rss_interval_image (g : ContinuousOn RSSOpen f (Set.Icc a b)) :
    Connected RSSOpen (f '' Set.Icc a b) :=
  connected_image (rss_connected Set.ordConnected_Icc) g

theorem intermediate_value (h : a ≤ b) (g : ContinuousOn RSSOpen f (Set.Icc a b))
    (p : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) : ∃ x ∈ Set.Icc a b, f x = y := by
  have k := rss_convex (rss_interval_image g)
  have l : f a ∈ f '' Set.Icc a b := ⟨a,⟨le_rfl,h⟩,rfl⟩
  have r : f b ∈ f '' Set.Icc a b := ⟨b,⟨h,le_rfl⟩,rfl⟩
  exact p.elim (fun u => k.out l r u) (fun v => k.out r l v)

theorem restrict_continuity {T : Set Surreal.{u} → Prop}
    (h : ContinuousOn T f X) {Y : Set Surreal.{u}} (k : Y ⊆ X) : ContinuousOn T f Y := by
  intro U u
  obtain ⟨V,v,t⟩ := h U u
  refine ⟨V,v,?_⟩
  ext z
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  exact and_congr_right fun hz => by
    have p := Set.ext_iff.mp t z
    simpa only [Set.mem_inter_iff,k hz,true_and] using p

theorem bracket_zero (l : a ≤ b) (h : ContinuousOn RSSOpen f (Set.Icc a b))
    (k : f a < 0 ∧ 0 < f b ∨ f b < 0 ∧ 0 < f a) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨z,hz,r⟩ := intermediate_value l h
    (k.imp (fun p => ⟨p.1.le,p.2.le⟩) (fun p => ⟨p.1.le,p.2.le⟩))
  have u : f a ≠ 0 := k.elim (fun p => p.1.ne) (fun p => p.2.ne')
  have v : f b ≠ 0 := k.elim (fun p => p.2.ne') (fun p => p.1.ne)
  exact ⟨z,⟨hz.1.lt_of_ne (fun e => u (e.symm ▸ r)),hz.2.lt_of_ne (fun e => v (e ▸ r))⟩,r⟩

theorem every_bracket_zero {G : Dissertation.SurdReview.Sides.{u}} (h : OrdinaryGap G)
    (g : ContinuousOn RSSOpen f Set.univ)
    (p : ∀ l ∈ G.L, ∀ r ∈ G.R, ∃ a ∈ G.L, ∃ b ∈ G.R, l ≤ a ∧ b ≤ r ∧
      (f a < 0 ∧ 0 < f b ∨ f b < 0 ∧ 0 < f a)) :
    ∀ l ∈ G.L, ∀ r ∈ G.R, ∃ z ∈ Set.Ioo l r, f z = 0 := by
  intro l u r v
  obtain ⟨a,ha,b,hb,i,j,k⟩ := p l u r v
  obtain ⟨z,hz,w⟩ := bracket_zero (h.1 _ ha _ hb).le (restrict_continuity g (Set.subset_univ _)) k
  exact ⟨z,⟨i.trans_lt hz.1,hz.2.trans_le j⟩,w⟩

end Dissertation.Phase2.Cuesta
