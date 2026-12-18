import SurrealAnalysis.BirthdayFields.P2CuestaRootSize
import SurrealAnalysis.BirthdayFields.P2SignSubfields

/-! The cardinal-height assertion of the preliminary sign facts.
The size of the initial generating set is measured in the larger universe.
One need only close the prefixes of the polynomial coefficients. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
open Polynomial Cardinal
open Dissertation.Phase2.Witness.Hull (RootClosed Over)
variable {S T : Set Surreal.{u}} {κ : Cardinal.{u+1}}

universe v
variable {K : Cardinal.{u}}

theorem prefix_cardinality (x : Surreal.{u}) :
    #({y | Prior y x} : Set Surreal) = Cardinal.lift.{u+1} (length x).card :=
  (Cardinal.mk_congr (predecessorIso x).toEquiv).trans (Ordinal.mk_Iio_ordinal _)

def generator (p : Polynomial Surreal.{u}) : Set Surreal.{u} :=
  ⋃ n : ℕ, {y | Extends y (p.coeff n)}

theorem generator_initial (p : Polynomial Surreal.{u}) : Initial (generator p) := by
  intro x h y a
  obtain ⟨n,m⟩ := Set.mem_iUnion.1 h
  exact Set.mem_iUnion.2 ⟨n,extends_trans a m⟩

theorem generator_size (h : ℵ₀ ≤ K) (p : Polynomial Surreal.{u})
    (a : Over (Facts.cardinalField h : Set Surreal) p) :
    #(generator p) ≤ Cardinal.lift.{u+1} K := by
  have inf : ℵ₀ ≤ Cardinal.lift.{u+1} K := by
    rw [← Cardinal.lift_aleph0.{u+1,u}]
    exact lift_le.2 h
  refine cover_omega inf _ (fun n => ?_)
  have m := (Facts.mem_cardinalField h _).1 (Witness.Hull.all_coeff _ a n)
  have incl : {y | Extends y (p.coeff n)} ⊆ insert (p.coeff n) {y | Prior y (p.coeff n)} := by
    intro x b
    by_cases e : x = p.coeff n
    · exact Or.inl e
    exact Or.inr ⟨b,e⟩
  apply (mk_le_mk_of_subset incl).trans
  apply mk_insert_le.trans
  rw [prefix_cardinality]
  exact (add_le_add (lift_le.2 m) (one_lt_aleph0.le.trans inf)).trans_eq
    (Cardinal.add_eq_self inf)

theorem cardinal_roots (h : ℵ₀ ≤ K) : RootClosed (Facts.cardinalField h) := by
  intro p nz a x e
  have inf : ℵ₀ ≤ Cardinal.lift.{u+1} K := by
    rw [← Cardinal.lift_aleph0.{u+1,u}]
    exact lift_le.2 h
  have over : Over (rootHull (generator p) : Set Surreal) p :=
    fun n _ => rootHull_contains _ (Set.mem_iUnion.2 ⟨n,extends_refl _⟩)
  have m := rootHull_closed _ p nz over x e
  have incl : {y | Prior y x} ⊆ (rootHull (generator p) : Set Surreal) :=
    fun y b => rootHull_initial (generator_initial p) x m y b.1
  apply (Facts.mem_cardinalField h _).2
  apply Cardinal.lift_le.{u+1}.1
  rw [← prefix_cardinality]
  exact (mk_le_mk_of_subset incl).trans (rootHull_count inf (generator_size h p a))

theorem epsilon_initial {T : Ordinal.{u}} (ht : Ordinal.omega0 ^ T = T) :
    Initial (Facts.epsilonField ht) := by
  intro x m y p
  exact (Facts.mem_epsilonField ht _).2
    ((show length y ≤ length x from p.1).trans_lt ((Facts.mem_epsilonField ht _).1 m))

theorem cardinal_real_closed (h : ℵ₀ ≤ K) : OrderedClosed.{v} (Facts.cardinalField h) :=
  maximal_of_initial (epsilon_initial (Facts.successor_height h)) (cardinal_roots h)

end Dissertation.Phase2.Cuesta.Ehrlich
