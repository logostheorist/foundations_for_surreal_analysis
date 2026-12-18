import SurrealAnalysis.Gaps.P2CuestaGapCenter

/-! A common center at all determined scales yields a Type II expression.
This includes the two banks at a number and both external endpoints. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff active)
variable {G : Sides.{u}} {e d : Scale.{u}} {x y : Surreal.{u}}

def commonBall (G : Sides.{u}) : Ball.{u} where
  mem x := ∀ e, Determined G e → e.strict.mem x
  zero := fun e _ => e.strict.zero
  smaller h w := fun e p => e.strict.smaller h (w e p)
  add h k := fun e p => e.strict.add (h e p) (k e p)

def commonCenter (G : Sides.{u}) (x : Surreal.{u}) :=
  ∀ e, Determined G e → Center G e x

theorem truncate_center (h : commonCenter G x) :
    commonCenter G ((commonBall G).trunc x) ∧
      ∀ d ∈ active ((commonBall G).trunc x), Determined G d := by
  refine ⟨fun e p => (h e p).move ((commonBall G).close x e p),?_⟩
  intro d hd
  by_contra k
  have t (z) (hz : d.weak.mem z) : (commonBall G).mem z := by
    intro e he
    exact Scale.nest (lt_of_not_ge fun u => k (he.up u)) _ hz
  exact hd (Ball.conditional_term x t)

def residualExponents (G : Sides.{u}) : Sides.{u} :=
  ⟨{a | ¬Determined G (onto a).choose},{a | Determined G (onto a).choose}⟩

theorem residual_section (G : Sides.{u}) : SectionGap (residualExponents G) := by
  constructor
  · intro a l b r
    by_contra! h
    exact l (Determined.up r (om_strict.monotone h))
  · intro a
    exact (Classical.em (Determined G (onto a).choose)).symm

theorem residual_higher (h : Determined G d) : power d ∈ (residualExponents G).R := by
  change Determined G (onto (power d)).choose
  rwa [Scale.ext_val (show (onto (power d)).choose.val = d.val from scale_value d)]

theorem common_iff (h : x ≠ 0) :
    (commonBall G).mem x ↔ ind x ∈ (residualExponents G).L := by
  constructor
  · exact fun t p => t _ p (ind_spec h).2
  · intro t e p k
    exact t (p.up (domScale ((show Dom e.val x from k).trans (ind_spec h).1)))

theorem common_side (g : SectionGap G) (l : x ∈ G.L) (r : y ∈ G.R) :
    ¬ (commonBall G).mem (x-y) := by
  obtain ⟨e,p,q⟩ := Scale.exists_scale (sub_ne_zero.mpr (g.1 _ l _ r).ne)
  exact fun t => t e ⟨x,l,y,r,p⟩ q

theorem common_left (g : SectionGap G) (h : commonCenter G x) (l : x ∈ G.L) :
    G = translateGap x (gapPower (residualExponents G)) := by
  have v (y : Surreal.{u}) :
      y ∈ G.L ↔ y-x ≤ 0 ∨ ind (y-x) ∈ (residualExponents G).L := by
    rcases le_or_gt y x with p|p
    · exact iff_of_true (g.lower l p) (.inl (sub_nonpos.mpr p))
    rw [or_iff_right (sub_pos.mpr p).not_le,← common_iff (sub_pos.mpr p).ne']
    exact ⟨fun t e d => Classical.byContradiction fun bad =>
      (g.1 _ t _ ((h e d y bad).2 p)).false,fun t =>
      (g.2 _).resolve_right fun r => common_side g l r ((commonBall G).symm t)⟩
  apply sides_ext
  · exact v
  · intro y
    have z := power_section (residual_section G)
    constructor
    · intro r
      exact (z.2 (y-x)).resolve_left fun u => (g.1 _ ((v y).mpr u) _ r).false
    · intro r
      exact (g.2 y).resolve_left fun u => (z.1 _ ((v y).mp u) _ r).false

theorem common_right (g : SectionGap G) (h : commonCenter G x) (r : x ∈ G.R) :
    G = translateGap x (reflectGap (gapPower (residualExponents G))) := by
  have v (y : Surreal.{u}) :
      y ∈ G.R ↔ -(y-x) ≤ 0 ∨ ind (-(y-x)) ∈ (residualExponents G).L := by
    rw [neg_sub]
    rcases le_or_gt x y with p|p
    · exact iff_of_true (g.upper r p) (.inl (sub_nonpos.mpr p))
    rw [or_iff_right (sub_pos.mpr p).not_le,← common_iff (sub_pos.mpr p).ne']
    exact ⟨fun t e d => Classical.byContradiction fun bad =>
      (g.1 _ ((h e d y (fun k => bad (e.strict.symm k))).1 p) _ t).false,fun t =>
      (g.2 _).resolve_left fun l => common_side g l r ((commonBall G).symm t)⟩
  apply sides_ext
  · intro y
    have z := power_section (residual_section G)
    constructor
    · intro l
      exact (z.2 (-(y-x))).resolve_left fun u => (g.1 _ l _ ((v y).mpr u)).false
    · intro l
      exact (g.2 y).resolve_right fun u => (z.1 _ ((v y).mp u) _ l).false
  · exact v

theorem common_typeII (g : SectionGap G) (h : commonCenter G x) : TypeII G := by
  obtain ⟨p,v⟩ := truncate_center h
  exact ⟨_,_,residual_section G,fun _ hd => residual_higher (v _ hd),
    (g.2 _).imp (common_left g p) (common_right g p)⟩

end Dissertation.Phase2.Cuesta
