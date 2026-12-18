import SurrealAnalysis.NormalForms.P2CuestaNetSigns
import SurrealAnalysis.NormalForms.P2CuestaScales
import Mathlib.Topology.Algebra.Order.Field

/-! Theorem 6(i). A missing positive root would split a small initial
field into two sides on which the same polynomial has opposite signs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
open Polynomial Filter

private theorem open_sides {K : Type*} [LinearOrderedField K] (n : ℕ) (b : K) :
    (∀ y : K, 0 ≤ y → y^n < b → ∃ z, y < z ∧ z^n < b) ∧
    (∀ y : K, 0 < y → b < y^n → ∃ z, z < y ∧ 0 < z ∧ b < z^n) := by
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  constructor
  · intro y _ h
    obtain ⟨l,u,d,m⟩ := ((continuous_id.pow n).continuousAt.eventually_lt
      (continuousAt_const (y := b)) h).exists_Ioo_subset
    obtain ⟨z,hz,k⟩ := exists_between d.2
    exact ⟨z,hz,m ⟨d.1.trans hz,k⟩⟩
  · intro y hy h
    obtain ⟨l,u,d,m⟩ := ((lt_mem_nhds hy).and
      ((continuousAt_const (y := b)).eventually_lt (continuous_id.pow n).continuousAt h)).exists_Ioo_subset
    obtain ⟨z,k,hz⟩ := exists_between d.1
    exact ⟨z,hz,m ⟨k,hz.trans d.2⟩⟩

theorem positive_root {b : Surreal.{u}} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    ∃ y : Surreal.{u}, 0 < y ∧ y^n = b := by
  obtain ⟨F,sm,inc,f,r⟩ := small_field ({b} : Set Surreal.{u})
  let c : F := ⟨b,inc (Set.mem_singleton _)⟩
  have hc : 0 < c := hb
  let L := {y : F | 0 ≤ y ∧ y^n < c}
  let R := {y : F | 0 < y ∧ c < y^n}
  have lo : (0 : F) ∈ L := ⟨le_rfl,by rw [zero_pow hn.ne']; exact hc⟩
  have hi : c+1 ∈ R := ⟨add_pos hc zero_lt_one,
    (lt_add_of_pos_right c zero_lt_one).trans_le
      (le_self_pow₀ (le_add_of_nonneg_left hc.le) hn.ne')⟩
  letI : Nonempty L := ⟨⟨_,lo⟩⟩
  letI : Nonempty R := ⟨⟨_,hi⟩⟩
  letI : NoMaxOrder L := ⟨fun y => by
    obtain ⟨z,h,k⟩ := (open_sides n c).1 _ y.property.1 y.property.2
    exact ⟨⟨z,y.property.1.trans h.le,k⟩,h⟩⟩
  letI : NoMinOrder R := ⟨fun y => by
    obtain ⟨z,h,k⟩ := (open_sides n c).2 _ y.property.1 y.property.2
    exact ⟨⟨z,k⟩,h⟩⟩
  let A : Sides.{u} := ⟨Subtype.val '' L,Subtype.val '' R⟩
  have : Small.{u} A.L := by dsimp [A]; infer_instance
  have : Small.{u} A.R := by dsimp [A]; infer_instance
  obtain ⟨x,p,_⟩ := small_value (A := A) (by
    rintro _ ⟨y,h,rfl⟩ _ ⟨z,k,rfl⟩
    exact (pow_lt_pow_iff_left h.1 k.1.le hn.ne').mp (h.2.trans k.2))
  have left (y : F) (h : y ∈ L) : y.val < x := p.1.1 _ ⟨y,h,rfl⟩
  have right (y : F) (h : y ∈ R) : x < y.val := p.1.2 _ ⟨y,h,rfl⟩
  have xp : 0 < x := left _ lo
  by_contra no
  have split (y : F) (h : 0 ≤ y) : y ∈ L ∨ y ∈ R := by
    rcases h.eq_or_lt with e|w
    · exact .inl (e ▸ lo)
    rcases lt_trichotomy (y^n) c with v|v|v
    · exact .inl ⟨h,v⟩
    · exact (no ⟨y.val,w,congrArg F.subtype v⟩).elim
    · exact .inr ⟨w,v⟩
  have nx : x ∉ F := by
    intro h
    rcases split ⟨x,h⟩ xp.le with u|u
    · exact lt_irrefl x (left _ u)
    · exact lt_irrefl x (right _ u)
  have s : First F x := by
    have sub : Initial (insert x (F : Set Surreal)) :=
      initial_insert f p (by rintro _ ⟨y,_,rfl⟩; exact y.property)
        (by rintro _ ⟨y,_,rfl⟩; exact y.property)
    intro t h
    exact (Set.mem_insert_iff.mp (sub x (Set.mem_insert _ _) t h.1)).resolve_left h.2
  have al : Approaches F x atTop (fun y : L => y.val.val) := by
    constructor
    · intro y h
      rcases lt_or_ge y 0 with u|u
      · exact Eventually.of_forall fun z => u.trans_le z.property.1
      have hy := (split _ u).resolve_right (fun k => h.asymm (right _ k))
      exact eventually_gt_atTop (⟨y,hy⟩ : L)
    · exact fun _ h => Eventually.of_forall fun z => (left _ z.property).trans h
  have ar : Approaches F x atBot (fun y : R => y.val.val) := by
    constructor
    · exact fun _ h => Eventually.of_forall fun z => h.trans (right _ z.property)
    · intro y h
      have hy := (split y (show 0 ≤ y from (xp.trans h).le)).resolve_left
        (fun k => h.asymm (left _ k))
      exact eventually_lt_atBot (⟨y,hy⟩ : R)
  let q : F[X] := X^n - C c
  obtain ⟨y,ey⟩ := (net_agree f s al r nx _ q le_rfl).exists
  obtain ⟨z,ez⟩ := (net_agree f s ar r nx _ q le_rfl).exists
  simp only [q,eval₂_sub,eval₂_X_pow,eval₂_C,sub_pos] at ey ez
  exact (not_lt_of_ge (show y.val.val^n ≤ F.subtype c from y.property.2.le))
    (ey.mp (ez.mpr z.property.2))

theorem comparable_roots {x y : Surreal.{u}} (p : 0 < x) (q : 0 ≤ y) :
    PowerComparable x y ↔ ∃ n : ℕ, 0 < n ∧ y ≤ x^n ∧
      ∃ r : Surreal.{u}, 0 < r ∧ r^n = x ∧ r ≤ y := by
  constructor
  · rintro ⟨n,h,l,k⟩
    obtain ⟨r,u,e⟩ := positive_root p h
    exact ⟨n,h,l,r,u,e,(root_bound h u.le q e).mp k⟩
  · rintro ⟨n,h,l,r,u,e,k⟩
    exact ⟨n,h,l,(root_bound h u.le q e).mpr k⟩

end Dissertation.Phase2.Cuesta.Ehrlich
