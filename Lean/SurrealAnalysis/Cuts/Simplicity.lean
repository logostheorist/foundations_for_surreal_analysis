import SurrealAnalysis.Uniformity.Coordinates

/-! Use the same quotient, canonical options and value predicate as genetic admission. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

def Extends (x y : Surreal.{u}) := (word x).Prefix (word y)

theorem exists_value (h : ∃ y, Between A y) : ∃! x, Presents A x := by
  obtain ⟨a,ha⟩ := h
  let S := length '' {y | Between A y}
  have hn : S.Nonempty := ⟨_,a,ha,rfl⟩
  obtain ⟨x,hx,e⟩ := csInf_mem hn
  have p : Presents A x :=
    ⟨hx,fun y hy => e.trans_le (csInf_le' (s := S) ⟨y,hy,rfl⟩)⟩
  exact ⟨x,p,fun _ q => unique_value q p⟩

theorem simplest (p : Presents A x) (h : Between A y) : Extends x y := by
  apply min_prefix
  rcases le_total x y with l|l
  · exact Or.inl ⟨le_rfl,l,fun t a b => p.2 t
      ⟨fun _ hi => (p.1.1 _ hi).trans_le a,fun _ hi => b.trans_lt (h.2 _ hi)⟩⟩
  · exact Or.inr ⟨l,le_rfl,fun t a b => p.2 t
      ⟨fun _ hi => (h.1 _ hi).trans_le a,fun _ hi => b.trans_lt (p.1.2 _ hi)⟩⟩

theorem ehrlich : Presents A x ↔ Between A x ∧ ∀ y, Between A y → Extends x y :=
  ⟨fun p => ⟨p.1,fun _ h => simplest p h⟩,fun h => ⟨h.1,fun _ hy => (h.2 _ hy).1⟩⟩

/-- A shorter day cannot intervene between words agreeing up to that day. -/
theorem no_earlier (a : x ≤ z) (b : z ≤ y)
    (h : ∀ i < length z + 1, (word x).plus i = (word y).plus i)
    (l : length z < length y) : False := by
  obtain ⟨t,m⟩ := separator (a.trans b)
  have d := m.2.2 z a b
  have r : t < y := lt_of_le_of_ne m.2.1 (fun e => (d.trans_lt l).ne (congrArg length e))
  have hp : Plus y (length t) := ⟨t,r,rfl,le_rfl,r.le,fun _ i => m.2.2 _ (m.1.trans i)⟩
  have eq := h (length t) (d.trans_lt (Order.lt_succ _))
  classical
  simp [word,hp,left m] at eq

def Timely (A : Sides.{u}) (x : Surreal.{u}) :=
  (∀ l ∈ A.L, length l < length x) ∧ ∀ r ∈ A.R, length r < length x

theorem timely (p : Presents A x) (t : Timely A x) :
    Between A y ↔ Extends x y := by
  refine ⟨simplest p,fun h => ⟨?_,?_⟩⟩
  · intro l hl
    exact lt_of_not_ge fun le => no_earlier le (p.1.1 l hl).le
      (fun i hi => (h.2 i (hi.trans_le (Order.succ_le_iff.mpr (t.1 l hl)))).symm) (t.1 l hl)
  · intro r hr
    exact lt_of_not_ge fun le => no_earlier (p.1.2 r hr).le le
      (fun i hi => h.2 i (hi.trans_le (Order.succ_le_iff.mpr (t.2 r hr))))
      ((t.2 r hr).trans_le h.1)

theorem canonical_interval : Between (canonical x) y ↔ Extends x y :=
  timely (canonical_presents x) ⟨fun _ h => prior_shorter h.1,fun _ h => prior_shorter h.1⟩

theorem tree_test (p : Presents A x) (T : Ordinal.{u}) :
    length x < T ↔ ∃ y, Between A y ∧ length y < T :=
  ⟨fun h => ⟨x,p.1,h⟩,fun ⟨y,hy,h⟩ => (p.2 y hy).trans_lt h⟩

theorem bvr_test (f : Surreal.{u} → Surreal.{u}) (cuts : Surreal.{u} → Sides.{u})
    (p : ∀ x, Presents (cuts x) (f x)) (a : Ordinal.{u}) :
    BVR f ≤ ↑a ↔ ∀ g x, length x < phi (a+1) g →
      ∃ y, Between (cuts x) y ∧ length y < phi (a+1) g := by
  rw [uniform_iff]
  exact ⟨fun h g x hx => (tree_test (p x) _).mp (h g x hx),
    fun h g x hx => (tree_test (p x) _).mpr (h g x hx)⟩
end Dissertation.B025
