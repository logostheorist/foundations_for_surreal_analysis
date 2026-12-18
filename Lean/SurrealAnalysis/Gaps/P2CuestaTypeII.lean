import SurrealAnalysis.Gaps.P2CuestaGapPower

/-! Type II gaps cannot be Cauchy limits. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Limits
variable {G H : Sides.{u}} {a b x y : Surreal.{u}}

def translateGap (a : Surreal.{u}) (G : Sides.{u}) : Sides.{u} :=
  ⟨{x | x-a ∈ G.L},{x | x-a ∈ G.R}⟩

def reflectGap (G : Sides.{u}) : Sides.{u} :=
  ⟨{x | -x ∈ G.R},{x | -x ∈ G.L}⟩

def TypeII (G : Sides.{u}) : Prop :=
  ∃ a : Surreal.{u}, ∃ H : Sides.{u}, SectionGap H ∧
    (∀ d ∈ Scale.active a, power d ∈ H.R) ∧
    (G = translateGap a (gapPower H) ∨ G = translateGap a (reflectGap (gapPower H)))

theorem translate_ordinary (h : OrdinaryGap (translateGap a G)) : OrdinaryGap G := by
  have v (x) : x ∈ G.L ↔ x+a ∈ (translateGap a G).L := by simp [translateGap]
  have w (x) : x ∈ G.R ↔ x+a ∈ (translateGap a G).R := by simp [translateGap]
  obtain ⟨s,e,⟨l,p⟩,⟨r,q⟩,f,g⟩ := h
  refine ⟨fun x i y j => (add_lt_add_iff_right a).mp (s _ ((v x).mp i) _ ((w y).mp j)),
    fun x => (e (x+a)).imp (v x).mpr (w x).mpr,⟨l-a,p⟩,⟨r-a,q⟩,?_,?_⟩
  · rintro ⟨x,b,t⟩
    exact f ⟨x+a,(v x).mp b,fun y k => sub_le_iff_le_add.mp (t (show y-a ∈ G.L from k))⟩
  · rintro ⟨x,b,t⟩
    exact g ⟨x+a,(w x).mp b,fun y k => le_sub_iff_add_le.mp (t (show y-a ∈ G.R from k))⟩

theorem reflect_ordinary (h : OrdinaryGap (reflectGap G)) : OrdinaryGap G := by
  have v (x) : x ∈ G.L ↔ -x ∈ (reflectGap G).R := by simp [reflectGap]
  have w (x) : x ∈ G.R ↔ -x ∈ (reflectGap G).L := by simp [reflectGap]
  obtain ⟨s,e,⟨l,p⟩,⟨r,q⟩,f,g⟩ := h
  refine ⟨fun x i y j => neg_lt_neg_iff.mp (s _ ((w y).mp j) _ ((v x).mp i)),
    fun x => (e (-x)).symm.imp (v x).mpr (w x).mpr,⟨-r,q⟩,⟨-l,p⟩,?_,?_⟩
  · rintro ⟨x,b,t⟩
    exact g ⟨-x,(v x).mp b,fun y k => neg_le.mp (t (show -y ∈ G.L from k))⟩
  · rintro ⟨x,b,t⟩
    exact f ⟨-x,(w x).mp b,fun y k => le_neg.mp (t (show -y ∈ G.R from k))⟩

theorem translate_narrow (h : Narrow (translateGap a G)) : Narrow G := by
  intro ε p
  obtain ⟨x,l,y,r,v⟩ := h ε p
  exact ⟨x-a,l,y-a,r,by rw [sub_sub_sub_cancel_right]; exact v⟩

theorem reflect_narrow (h : Narrow (reflectGap G)) : Narrow G := by
  intro ε p
  obtain ⟨x,l,y,r,v⟩ := h ε p
  exact ⟨-y,r,-x,l,by rw [neg_sub_neg]; exact v⟩

theorem power_shift (h : SectionGap H) (p : a ∈ H.L) (l : x ∈ (gapPower H).L) :
    x + omegaMap a ∈ (gapPower H).L := by
  rcases le_or_gt x 0 with q|q
  · have u : omegaMap a ∈ (gapPower H).L := .inr ((ind_omega a).symm ▸ p)
    exact (power_section h).lower u (add_le_of_nonpos_left q)
  · have r := l.resolve_left q.not_le
    have t : max (ind x) a ∈ H.L := by
      rcases le_total (ind x) a with m|m
      · rwa [max_eq_right m]
      · rwa [max_eq_left m]
    have v := ind_add q.ne' (omega_pos a).ne' (add_pos q (omega_pos a)).ne'
    rw [ind_omega] at v
    exact .inr (h.lower t v)

theorem power_not_narrow (h : SectionGap H) (g : OrdinaryGap (gapPower H)) :
    ¬ Narrow (gapPower H) := by
  have v : H.L.Nonempty := by
    by_contra k
    exact g.2.2.2.2.1 ⟨0,.inl le_rfl,fun _ t => t.resolve_right (fun p => k ⟨_,p⟩)⟩
  obtain ⟨d,p⟩ := v
  intro t
  obtain ⟨l,u,r,w,m⟩ := t _ (omega_pos d)
  exact (g.1 _ (power_shift h p u) _ w).not_le (by linarith)

theorem typeII_not_narrow (g : OrdinaryGap G) (k : TypeII G) : ¬ Narrow G := by
  obtain ⟨a,H,h,_,rfl|rfl⟩ := k
  · exact fun t => power_not_narrow h (translate_ordinary g) (translate_narrow t)
  · exact fun t => power_not_narrow h (reflect_ordinary (translate_ordinary g))
      (reflect_narrow (translate_narrow t))

theorem typeII_excluded {f : Surreal.{u} → Surreal.{u}} (g : OrdinaryGap G)
    (v : pair f a = G) (h : CauchyAt f a) : ¬ TypeII G := fun k =>
  typeII_not_narrow g k ((bracket_criterion g ((gap_approach g).mp v)).mp h)

theorem infinity_typeII : TypeII infinityCut.{u} := by
  refine ⟨0,lowerBank 0,section_lower_bank _,?_,.inl ?_⟩
  · intro d hd
    exact False.elim ((d.nonzero_iff.mpr hd) (Dissertation.Phase2.NormalForm.coeff_zero _))
  · rw [power_infinity]
    apply sides_ext <;> intro x <;> simp [translateGap]

end Dissertation.Phase2.Cuesta
