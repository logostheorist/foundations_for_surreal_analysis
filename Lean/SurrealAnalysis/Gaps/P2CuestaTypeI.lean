import SurrealAnalysis.Limits.P2CuestaGapRank

/-! An ordinal-length sum is read by its first different coefficient.
For a narrow gap we construct that sum and prove that every such
representation has exponents tending to Off. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Limits
open Scale (coeff)
variable {G : Sides.{u}} {e d : Scale.{u}} {c : Scale.{u} → ℝ}

structure ClassSeries where
  exponent : Ordinal.{u} → Surreal.{u}
  scalar : Ordinal.{u} → ℝ
  decreasing : StrictAnti exponent
  nonzero : ∀ i, scalar i ≠ 0

def ClassSeries.Enumerates (s : ClassSeries.{u}) (c : Scale.{u} → ℝ) :=
  ∀ (e : Scale.{u}) (r : ℝ), (c e = r ∧ r ≠ 0) ↔
    ∃ i, s.exponent i = power e ∧ s.scalar i = r

def ClassSeries.Represents (s : ClassSeries.{u}) (G : Sides.{u}) :=
  ∃ c, s.Enumerates c ∧ FirstComparison G c

def ClassSeries.TendsOff (s : ClassSeries.{u}) :=
  ∀ a : Surreal.{u}, ∃ i, ∀ j ≥ i, s.exponent j < a

def TypeI (G : Sides.{u}) := ∃ s : ClassSeries.{u}, s.Represents G
def TypeIa (G : Sides.{u}) := ∃ s : ClassSeries.{u}, s.Represents G ∧ s.TendsOff

def gapScale (g : OrdinaryGap G) (h : Narrow G) (i : Ordinal.{u}) :=
  (gapRank_full g h i).choose

theorem gapScale_spec (g : OrdinaryGap G) (h : Narrow G) (i : Ordinal.{u}) :
    gapCoeff G (gapScale g h i) ≠ 0 ∧ gapRank g h (gapScale g h i) = i :=
  (gapRank_full g h i).choose_spec

theorem gapScale_at (g : OrdinaryGap G) (h : Narrow G) (p : gapCoeff G e ≠ 0) :
    gapScale g h (gapRank g h e) = e := by
  let i := gapRank g h e
  have k := gapRank_injective g h (a₁ := ⟨gapScale g h i,(gapScale_spec g h i).1⟩)
    (a₂ := ⟨e,p⟩) (gapScale_spec g h i).2
  exact congrArg Subtype.val k

def classForm (g : OrdinaryGap G) (h : Narrow G) : ClassSeries.{u} where
  exponent i := power (gapScale g h i)
  scalar i := gapCoeff G (gapScale g h i)
  nonzero i := (gapScale_spec g h i).1
  decreasing := by
    intro i j l
    apply power_lt.mpr
    by_contra! k
    rcases k.eq_or_lt with t|t
    · have v := congrArg (gapRank g h) (Scale.ext_val t)
      rw [(gapScale_spec g h i).2,(gapScale_spec g h j).2] at v
      exact l.ne v
    · have v := gapRank_lt g h (gapScale_spec g h j).1 t
      rw [(gapScale_spec g h i).2,(gapScale_spec g h j).2] at v
      exact l.asymm v

theorem classForm_represents (g : OrdinaryGap G) (h : Narrow G) :
    (classForm g h).Represents G := by
  refine ⟨gapCoeff G,fun e r => ?_,narrow_comparison g h⟩
  change _ ↔ ∃ i, power (gapScale g h i) = power e ∧ gapCoeff G (gapScale g h i) = r
  constructor
  · rintro ⟨rfl,p⟩
    exact ⟨gapRank g h e,by rw [gapScale_at g h p],by rw [gapScale_at g h p]⟩
  · rintro ⟨i,k,rfl⟩
    have v := congrArg omegaMap k
    rw [scale_value,scale_value] at v
    exact ⟨congrArg _ (Scale.ext_val v).symm,(gapScale_spec g h i).1⟩

theorem forced_coefficients (g : OrdinaryGap G) (h : Narrow G) (v : FirstComparison G c) :
    c = gapCoeff G := by
  funext e
  obtain ⟨l,r,t⟩ := stable_exists g.1 h e
  obtain ⟨d,u,p,_⟩ := v l
  obtain ⟨f,w,_,q⟩ := v r
  have a := p.mp t.left
  have b := q.mp t.right
  by_contra ne
  have l₁ : e.val ≤ d.val := le_of_not_gt fun i =>
    ne ((u.2 e i).symm.trans (t.trunc g.1 le_rfl).1.symm)
  have l₂ : e.val ≤ f.val := le_of_not_gt fun i =>
    ne ((w.2 e i).symm.trans (t.trunc g.1 le_rfl).2.symm)
  rcases lt_trichotomy d.val f.val with k|k|k
  · exact w.1 (((t.weaken l₂).agree).symm.trans (u.2 f k))
  · rw [Scale.ext_val k,(t.weaken l₂).agree] at a
    exact a.asymm b
  · exact u.1 ((t.weaken l₁).agree.trans (w.2 d k))

theorem exponent_limit (g : OrdinaryGap G) (h : Narrow G)
    {s : ClassSeries.{u}} (v : s.Represents G) : s.TendsOff := by
  obtain ⟨c,f,k⟩ := v
  rw [forced_coefficients g h k] at f
  intro a
  obtain ⟨e,rfl⟩ := onto a
  obtain ⟨d,p,m⟩ := gap_support_unbounded g h e
  obtain ⟨i,u,_⟩ := (f d _).mp ⟨rfl,p⟩
  exact ⟨i,fun j l => (s.decreasing.antitone l).trans_lt (u.trans_lt (power_lt.mpr m))⟩

theorem narrow_typeIa (g : OrdinaryGap G) (h : Narrow G) : TypeIa G :=
  ⟨classForm g h,classForm_represents g h,exponent_limit g h (classForm_represents g h)⟩

theorem cauchy_typeIa {f : Surreal.{u} → Surreal.{u}} {a : Surreal.{u}}
    (g : OrdinaryGap G) (v : pair f a = G) (h : CauchyAt f a) : TypeIa G :=
  narrow_typeIa g ((bracket_criterion g ((gap_approach g).mp v)).mp h)

end Dissertation.Phase2.Cuesta
