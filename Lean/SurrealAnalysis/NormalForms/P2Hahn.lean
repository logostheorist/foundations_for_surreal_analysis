import SurrealAnalysis.NormalForms.P2Pure

/-! Realization of an arbitrary ordinal sequence with strictly decreasing
exponents. At every stage make a small cut over all earlier indices and
all enclosing dyadic rationals. Zero and limit stages use the same proof. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm.Series
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Scale (coeff)
variable (s : Series.{u})

abbrev Ix := Set.Iio s.size

def scale (i : s.Ix) : Scale.{u} := (onto (s.exponent i)).choose

theorem index_power (i : s.Ix) : power (s.scale i) = s.exponent i :=
  (onto _).choose_spec

theorem index_value (i : s.Ix) : (s.scale i).val = omegaMap (s.exponent i) :=
  (scale_value _).symm.trans (congrArg omegaMap (s.index_power i))

theorem reverse (i j : s.Ix) : (s.scale j).val < (s.scale i).val ↔ i < j := by
  rw [← power_lt,s.index_power,s.index_power,s.decreasing.lt_iff_lt]

theorem index_injective : Function.Injective s.scale := by
  intro i j e
  exact s.decreasing.injective ((s.index_power i).symm.trans
    ((congrArg power e).trans (s.index_power j)))

/-- No unlisted coefficient can be nonzero, including beyond a limit of
the support. The second clause rules out spurious later summands. -/
structure Initial (v : Ordinal.{u}) (x : Surreal.{u}) : Prop where
  at_index : ∀ i : s.Ix, i.val < v → coeff x (s.scale i) = s.scalar i
  only : ∀ d, coeff x d ≠ 0 → ∃ i : s.Ix, i.val < v ∧ s.scale i = d

variable {s} {v w : Ordinal.{u}} {x y : Surreal.{u}} {i j : s.Ix}

theorem initial_iff : s.Initial s.size x ↔ s.Represents x := by
  constructor
  · intro h d r
    constructor
    · rintro ⟨rfl,ne⟩
      obtain ⟨i,hi,rfl⟩ := h.only d ne
      exact ⟨i,(s.index_power i).symm,(h.at_index i hi).symm⟩
    · rintro ⟨i,a,rfl⟩
      have e : s.scale i = d := Scale.ext_val
        ((s.index_value i).trans ((congrArg omegaMap a).trans (scale_value d)))
      exact ⟨e ▸ h.at_index i i.property,s.nonzero i⟩
  · intro h
    constructor
    · intro i _
      exact ((h _ _).mpr ⟨i,(s.index_power i).symm,rfl⟩).1
    · intro d ne
      obtain ⟨i,a,_⟩ := (h d _).mp ⟨rfl,ne⟩
      exact ⟨i,i.property,Scale.ext_val
        ((s.index_value i).trans ((congrArg omegaMap a).trans (scale_value d)))⟩

theorem Initial.unique (a : s.Initial v x) (b : s.Initial v y) : x = y := by
  apply Scale.coeff_injective
  funext e
  by_cases ne : coeff x e ≠ 0
  · obtain ⟨i,hi,rfl⟩ := a.only e ne
    exact (a.at_index _ hi).trans (b.at_index _ hi).symm
  · by_cases p : coeff y e ≠ 0
    · obtain ⟨i,hi,rfl⟩ := b.only e p
      exact (a.at_index _ hi).trans (b.at_index _ hi).symm
    exact (not_ne_iff.mp ne).trans (not_ne_iff.mp p).symm

theorem Initial.off (a : s.Initial i.val x) {d : Scale.{u}} (l : d.val ≤ (s.scale i).val) :
    coeff x d = 0 := by
  by_contra h
  obtain ⟨k,hk,rfl⟩ := a.only _ h
  exact ((s.reverse k i).mpr hk).not_le l

theorem Initial.before (a : s.Initial i.val x) (b : s.Initial w y) (h : i.val ≤ w) :
    Above (s.scale i) y x := by
  intro d l
  by_cases ne : coeff x d ≠ 0
  · obtain ⟨k,hk,rfl⟩ := a.only _ ne
    exact (b.at_index _ (hk.trans_le h)).trans (a.at_index _ hk).symm
  by_cases p : coeff y d ≠ 0
  · obtain ⟨k,hk,rfl⟩ := b.only _ p
    exact (b.at_index _ hk).trans (a.at_index _ ((s.reverse k i).mp l)).symm
  exact (not_ne_iff.mp p).trans (not_ne_iff.mp ne).symm

theorem Initial.trunc (a : s.Initial i.val x) (b : s.Initial w y) (h : i.val ≤ w) :
    (s.scale i).weak.trunc y = x := by
  apply Scale.coeff_injective
  funext d
  rw [Scale.weak_coeff]
  split
  next l => exact a.before b h d l
  next l => exact (a.off (le_of_not_gt l)).symm

variable (s v) (p : s.Ix → Surreal.{u})

def lowerKeys := {t : s.Ix × Dyad // t.1.val < v ∧ t.2.value < s.scalar t.1}
def upperKeys := {t : s.Ix × Dyad // t.1.val < v ∧ s.scalar t.1 < t.2.value}

def cut : Sides.{u} :=
  ⟨Set.range fun k : s.lowerKeys v => p k.val.1 + k.val.2.scaled (s.scale k.val.1),
   Set.range fun k : s.upperKeys v => p k.val.1 + k.val.2.scaled (s.scale k.val.1)⟩

theorem small_sides : Small.{u} (s.cut v p).L ∧ Small.{u} (s.cut v p).R := by
  unfold cut
  dsimp
  unfold lowerKeys upperKeys Ix
  exact ⟨small_range _,small_range _⟩

variable {s v p}
def Prefixes (s : Series.{u}) (v : Ordinal.{u}) (p : s.Ix → Surreal.{u}) :=
  ∀ i : s.Ix, i.val < v → s.Initial i.val (p i)

theorem test_cut (a : s.Prefixes v p) : Between (s.cut v p) y ↔
    ∀ i : s.Ix, i.val < v → Above (s.scale i) y (p i) ∧ coeff y (s.scale i) = s.scalar i := by
  constructor
  · intro h i hi
    apply (bracket_test ((a i hi).off le_rfl)).mp
    exact ⟨fun q l => h.1 _ ⟨⟨(i,q),hi,l⟩,rfl⟩,fun q l => h.2 _ ⟨⟨(i,q),hi,l⟩,rfl⟩⟩
  · intro h
    constructor
    · rintro _ ⟨⟨⟨i,q⟩,hi,l⟩,rfl⟩
      exact ((bracket_test ((a i hi).off le_rfl)).mpr (h i hi)).1 q l
    · rintro _ ⟨⟨⟨i,q⟩,hi,l⟩,rfl⟩
      exact ((bracket_test ((a i hi).off le_rfl)).mpr (h i hi)).2 q l

theorem cut_separated (a : s.Prefixes v p) : Separated (s.cut v p) := by
  rintro _ ⟨⟨⟨i,q⟩,hi,hq⟩,rfl⟩ _ ⟨⟨⟨j,t⟩,hj,ht⟩,rfl⟩
  change p i + q.scaled (s.scale i) < p j + t.scaled (s.scale j)
  have u := a i hi
  have b := a j hj
  rcases lt_trichotomy i j with l|rfl|l
  · have k := (s.reverse i j).mpr l
    apply compare_coeff (e := s.scale i)
    · intro d m
      exact (scaled_above q _ _ d m).trans
        (((scaled_above t _ _ d (k.trans m)).trans (u.before b l.le d m)).symm)
    · rw [scaled_at _ _ _ (u.off le_rfl),scaled_above _ _ _ _ k,b.at_index i l]
      exact hq
  · apply compare_coeff (e := s.scale i)
      (fun d m => (scaled_above q _ _ d m).trans (scaled_above t _ _ d m).symm)
    rw [scaled_at _ _ _ (u.off le_rfl),scaled_at _ _ _ (u.off le_rfl)]
    exact lt_trans hq ht
  · have k := (s.reverse j i).mpr l
    apply compare_coeff (e := s.scale j)
    · intro d m
      exact ((scaled_above q _ _ d (k.trans m)).trans (b.before u l.le d m)).trans
        (scaled_above t _ _ d m).symm
    · rw [scaled_at _ _ _ (b.off le_rfl),scaled_above _ _ _ _ k,u.at_index j l]
      exact ht


/-- When every chosen scale exceeds d, removing the entire tail at d
preserves all tests. Minimality of the separator removes that tail. -/
theorem realize_cut (a : s.Prefixes v p) (b : Presents (s.cut v p) x) : s.Initial v x := by
  have h := (test_cut a).mp b.1
  refine ⟨fun i hi => (h i hi).2,?_⟩
  intro d ne
  by_cases c : ∃ i : s.Ix, i.val < v ∧ (s.scale i).val ≤ d.val
  · obtain ⟨i,hi,l⟩ := c
    rcases l.eq_or_lt with e|l
    · exact ⟨i,hi,Scale.ext_val e⟩
    · exact (a i hi).only d ((h i hi).1 d l ▸ ne) |>.imp fun _ z => ⟨z.1.trans hi,z.2⟩
  have m (i : s.Ix) (hi : i.val < v) : d.val < (s.scale i).val :=
    lt_of_not_ge (fun l => c ⟨i,hi,l⟩)
  have tr : Between (s.cut v p) (d.weak.trunc x) := by
    apply (test_cut a).mpr
    intro i hi
    constructor
    · intro e l
      rw [Scale.weak_coeff,if_pos ((m i hi).trans l)]
      exact (h i hi).1 _ l
    · rw [Scale.weak_coeff,if_pos (m i hi)]
      exact (h i hi).2
  have eq := Dissertation.SurdReview.unique_value b
    (show Presents (s.cut v p) (d.weak.trunc x) from
      ⟨tr,fun z g => (d.weak.shorter _).trans (b.2 z g)⟩)
  exact (ne (by rw [eq,Scale.weak_coeff,if_neg (lt_irrefl _)] )).elim

theorem initial_exists (s : Series.{u}) (v : Ordinal.{u}) : ∃ x, s.Initial v x := by
  induction v using Ordinal.induction with
  | h v ih =>
    have aux (i : s.Ix) : ∃ x, i.val < v → s.Initial i.val x := by
      by_cases hi : i.val < v
      · obtain ⟨x,hx⟩ := ih i.val hi
        exact ⟨x,fun _ => hx⟩
      exact ⟨0,fun l => (hi l).elim⟩
    choose f hf using aux
    haveI := (small_sides s v f).1
    haveI := (small_sides s v f).2
    obtain ⟨x,hx,_⟩ := small_value (cut_separated hf)
    exact ⟨x,realize_cut hf hx⟩

def partialSum (s : Series.{u}) (v : Ordinal.{u}) := (initial_exists s v).choose
theorem initial_sum (s : Series.{u}) (v : Ordinal.{u}) : s.Initial v (s.partialSum v) :=
  (initial_exists s v).choose_spec

def total (s : Series.{u}) := s.partialSum s.size

theorem represents_total (s : Series.{u}) : s.Represents s.total :=
  initial_iff.mp (s.initial_sum s.size)

theorem hahn_exists_unique (s : Series.{u}) : ∃! x, s.Represents x :=
  ⟨s.total,s.represents_total,fun _ h => unique_value h s.represents_total⟩

theorem formula (a : s.Prefixes v p) : Presents (s.cut v p) (s.partialSum v) := by
  haveI := (small_sides s v p).1
  haveI := (small_sides s v p).2
  obtain ⟨x,hx,_⟩ := small_value (cut_separated a)
  exact (realize_cut a hx).unique (s.initial_sum v) ▸ hx

theorem dyadic_recursion (s : Series.{u}) (v : Ordinal.{u}) :
    Presents (s.cut v (fun i => s.partialSum i.val)) (s.partialSum v) :=
  formula (fun i _ => initial_sum _ i.val)

theorem sum_zero (s : Series.{u}) : s.partialSum 0 = 0 := by
  apply (s.initial_sum 0).unique
  exact ⟨fun i hi => (hi.not_le (Ordinal.zero_le _)).elim,fun d h => (h (coeff_zero d)).elim⟩

theorem term_at (i : s.Ix) (hi : i.val < v) :
    Scale.term (s.partialSum v) (s.scale i) = pure (s.scale i) (s.scalar i) := by
  apply Scale.coeff_injective
  funext d
  rw [Scale.term_coeff,pure_coeff]
  split
  next e =>
    rw [← Scale.ext_val e]
    exact (s.initial_sum v).at_index _ hi
  · rfl

theorem sum_succ (i : s.Ix) :
    s.partialSum (Order.succ i.val) = s.partialSum i.val + pure (s.scale i) (s.scalar i) := by
  let y := s.partialSum (Order.succ i.val)
  have h := s.initial_sum (Order.succ i.val)
  have t : (s.scale i).strict.trunc y = y := by
    apply Scale.coeff_injective
    funext d
    rw [Scale.strict_coeff]
    split
    · rfl
    next l =>
      symm
      by_contra a
      obtain ⟨j,hj,rfl⟩ := h.only _ a
      exact (Order.lt_succ_iff.mp hj).not_lt ((s.reverse i j).mp (lt_of_not_ge l))
  rw [← term_at i (Order.lt_succ _),Scale.term,
    (s.initial_sum i.val).trunc h (Order.lt_succ _).le,t,add_sub_cancel]

theorem proper_prefix (l : v < w) (h : w ≤ s.size) :
    Prior (s.partialSum v) (s.partialSum w) := by
  let i : s.Ix := ⟨v,l.trans_le h⟩
  have a := s.initial_sum i.val
  have b := s.initial_sum w
  refine ⟨truncation_prefix ⟨_,a.trunc b l.le⟩,?_⟩
  intro e
  exact s.nonzero i ((b.at_index _ l).symm.trans
    ((congrArg (fun x => coeff x (s.scale i)) e).symm.trans (a.off le_rfl)))

end Dissertation.Phase2.NormalForm.Series

namespace Dissertation.Phase2.NormalForm

/-- The bijection uses the formal coefficient identities in both directions. -/
def seriesEquivalence : Series.{u} ≃ Surreal.{u} where
  toFun := Series.total
  invFun := form
  left_inv s := series_unique (represents_form _) s.represents_total
  right_inv x := unique_value (form x).represents_total (represents_form x)

end Dissertation.Phase2.NormalForm
