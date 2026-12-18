import SurrealAnalysis.Passing.P2Passing
import SurrealAnalysis.Reduction.P2ReductionClass

/-! Addendum 3. Interval descriptions, with the empty intersection
and the two boundary cases at zero made explicit. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal)
open Dissertation.ChainReview
local notation "ι" => Ordinal.toSurreal
variable {x y z : Surreal.{u}} {p q r : Pair.{u}}
open B045
open Passing (Index)
open scoped Cuesta

theorem nonordinal_interval (h : ¬∃ a, y = ι a) (p : 0 < y) :
    Passing.Red x y ↔ ∀ j < alpha y, ι j < x ∧ x < y := by
  have a : 0 < alpha y := toSurreal.lt_iff_lt.mp (by rw [emb_zero];exact p.trans_le (major _))
  constructor
  · rintro ⟨l,m⟩ j hj
    rw [← (first_rule l h).mp m] at hj
    exact ⟨lt_of_not_ge fun u => hj.not_le (least u),l⟩
  intro k
  have l := (k 0 a).2
  exact ⟨l,(first_rule l h).mpr ((mono l.le).eq_of_not_lt fun t => (k _ t).1.not_le (major _))⟩

theorem negative (h : y < 0) : Passing.Red x y ↔ x < y :=
  ⟨And.left,fun t => Passing.cell_test.mpr ⟨t,h.trans_le (nonneg _)⟩⟩

theorem ordinal_interval {a : Ordinal.{u}} {r s : ℝ} (u : ¬ dyadic r) :
    Red (x,s) (ι a,r) ↔ x < ι a ∧ ∀ j < a, ι j < x := by
  have ok : Allowed (ι a,r) := ⟨fun t => u (by rw [show r = 0 from t]; exact dyadic_zero),fun _ _ => u⟩
  rw [reduction_iff ok]
  change x < ι a ∧ alpha x = alpha (ι a) ↔ _
  rw [fixed]
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l,fun _ h => lt_of_not_ge fun t => h.not_le (least t)⟩
  rintro ⟨l,v⟩
  exact ⟨l,(least l.le).eq_of_not_lt fun t => (v _ t).not_le (major _)⟩

theorem nonempty_intersection {a : Ordinal.{u}} {r s : ℝ} (u : ¬dyadic r) (p : 0 < a) :
    Red (x,s) (ι a,r) ↔ ∀ j < a, ι j < x ∧ x < ι a := by
  rw [ordinal_interval u]
  exact ⟨fun h j hj => ⟨h.2 j hj,h.1⟩,fun h => ⟨(h _ p).2,fun j hj => (h j hj).1⟩⟩

theorem empty_intersection :
    let q : Pair.{u} := (0,1/3)
    Allowed q ∧ (∀ j < (0:Ordinal.{u}), ι j < q.1 ∧ q.1 < 0) ∧ ¬ Red q q := by
  intro q
  exact ⟨⟨by change (1:ℝ)/3 ≠ 0;norm_num,fun _ _ => third⟩,
    fun j t => (t.not_le (Ordinal.zero_le _)).elim,irrefl _⟩

theorem translated (h : x < y) (z : Surreal.{u}) :
    Passing.Red (x+z) (y+z) ↔ y+z < ι (alpha (x+z)) :=
  Passing.cell_test.trans (and_iff_right (add_lt_add_right h _))

theorem failure (h : x < y) (z : Surreal.{u}) :
    ¬ Passing.Red (x+z) (y+z) ↔ ∃ j : Ordinal.{u}, x+z ≤ ι j ∧ ι j ≤ y+z := by
  rw [Passing.Red,and_iff_right (add_lt_add_right h _),shared_cell (add_lt_add_right h _),not_not]

theorem translation_class (h : x < y) (z : Surreal.{u}) :
    ¬ Passing.Red (x+z) (y+z) ↔ ∃ j : Ordinal.{u}, ι j - y ≤ z ∧ z ≤ ι j - x := by
  rw [Passing.Red,and_iff_right (add_lt_add_right h _),translated_failure h]

theorem second_translation (h : Red p q) (z : Surreal.{u}) :
    ¬ Passing.Red (p.1+z) (q.1+z) ↔ ∃ j : Ordinal.{u}, ι j - q.1 ≤ z ∧ z ≤ ι j - p.1 :=
  translation_class h.1 _

theorem preserving (h : Passing.Red x y) (z : Surreal.{u}) :
    Passing.Red (x+z) (y+z) ↔ ∀ j : Ordinal.{u}, z < ι j-y ∨ ι j-x < z := by
  refine Iff.trans (not_not.symm.trans (not_congr (translation_class h.1 z))) ?_
  push_neg
  exact ⟨fun g j => or_iff_not_imp_left.mpr (fun l => g _ (le_of_not_gt l)),
    fun g j l => (g j).resolve_left (not_lt.mpr l)⟩

theorem negative_sum (l : x < y) (p : y < 0) (g : z < 0) :
    Passing.Red (x+z) (y+z) := (negative (add_neg p g)).mpr (add_lt_add_right l _)

theorem second_at_zero (h : x < 0) {r s : ℝ} (n : ¬dyadic r) :
    Red (x,s) (0,r) ∧ Follows x 0 := by
  have a := (alpha_zero_iff _).mpr h.le
  have t := follows_ordinal (a := 0) (by rwa [emb_zero] : x < ι 0) a
  rw [emb_zero] at t
  exact ⟨⟨h,.inr ⟨t,n⟩⟩,t⟩

theorem zero_disagreement :
    let b : Surreal.{u} := -1
    let c : Surreal.{u} := 1/2
    0 < c ∧ b < 0 ∧ Red (b,1) (0,1/3) ∧ Follows b 0 ∧
      ¬Passing.Red (b+c) c ∧ ¬(-b < c) := by
  intro b c
  have l : b < 0 := by unfold b;norm_num
  have p : 0 < c := by unfold c;norm_num
  have k : b+c < 0 := by unfold b c;norm_num
  exact ⟨p,l,(second_at_zero (s := 1) l third).1,(second_at_zero (s := 1) l third).2,
    fun h => Passing.no_crossing h ⟨k,p⟩,by unfold b c;norm_num⟩

end Dissertation.Phase2.Reduction
