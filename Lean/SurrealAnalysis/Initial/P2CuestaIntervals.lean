import SurrealAnalysis.Initial.P2CuestaTreeIntersection
import SurrealAnalysis.Gaps.P2CuestaExamples
import SurrealAnalysis.Initial.InitialOrders

/-! The one-point example and the descending family of convex classes.
The canonical sides of the simplest members lose the upper condition. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Tree
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs
variable {X : Type (u+1)} (T : Signs.Tree X) {x y z : X}

open Ordinal (toSurreal omega0)
open Dissertation.B060 (le_length length_ordinal lt_ordinal_of_length_lt)

theorem ordinal_prefix {a : Ordinal.{u}} {x : Surreal.{u}} (h : toSurreal a ≤ x) :
    Extends (toSurreal a) x := by
  apply birthday_cone.1
  refine ⟨fun _ l => l.2.trans_le h,fun t r => ?_⟩
  have k := r.1
  rw [length_ordinal] at k
  exact False.elim ((lt_ordinal_of_length_lt k).asymm r.2)

theorem ordinal_prior {x : Surreal.{u}} {a : Ordinal.{u}} :
    Prior x (toSurreal a) ↔ ∃ i < a, toSurreal i = x := by
  constructor
  · intro h
    have l := prior_shorter h
    rw [length_ordinal] at l
    exact ⟨_,l,prefix_unique (ordinal_prefix (toSurreal.monotone l.le)) h.1 (length_ordinal _)⟩
  · rintro ⟨i,l,rfl⟩
    exact ⟨ordinal_prefix (toSurreal.monotone l.le),(toSurreal.strictMono l).ne⟩

theorem nat_eq (n : ℕ) : toSurreal (n : Ordinal.{u}) = (n : Surreal.{u}) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,Dissertation.B049.emb_zero]
  | succ n h => rw [Ordinal.natCast_succ,emb_succ,h,Nat.cast_succ]

theorem nat_strict : StrictMono (fun n : ℕ => (n : Surreal.{u})) := by
  intro a b h
  dsimp
  rw [← nat_eq,← nat_eq]
  exact toSurreal.strictMono (Nat.cast_lt.2 h)

def finiteAbove (n : ℕ) := {x : Surreal.{u} | (n : Surreal) < x ∧ ∃ m : ℕ, x < m}

theorem finiteAbove_failure :
    (∀ i, (↑(i+1 : ℕ) : Surreal.{u}) ∈ finiteAbove i) ∧
    Antitone finiteAbove.{u} ∧
    (∀ i, ∀ x ∈ finiteAbove i, ∀ y ∈ finiteAbove i, ∀ z, x ≤ z → z ≤ y → z ∈ finiteAbove.{u} i) ∧
    ¬ ∃ x, ∀ i, x ∈ finiteAbove.{u} i :=
  B107.convex_failure _ nat_strict

theorem simplest_finiteAbove (n : ℕ) :
    ∀ x ∈ finiteAbove.{u} n, Extends (↑(n+1 : ℕ)) x := by
  intro x hx
  have p : Presents (⟨{↑n},∅⟩ : Sides.{u}) (↑(n+1 : ℕ)) := by
    refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
    · rintro _ rfl
      exact nat_strict (Nat.lt_succ_self n)
    intro y h
    rw [← nat_eq,length_ordinal,Ordinal.natCast_succ,Order.succ_le_iff]
    have k : (n : Surreal) < y := h.1 _ rfl
    rw [← nat_eq] at k
    exact toSurreal.lt_iff_lt.1 (k.trans_le (le_length y))
  exact simplest p ⟨fun _ h => (show _ = (n : Surreal) from h).trans_lt hx.1,
    fun _ h => False.elim h⟩

def canonicalUnion : Sides.{u} :=
  ⟨⋃ n : ℕ, (canonical (↑(n+1 : ℕ) : Surreal)).L,⋃ n : ℕ, (canonical (↑(n+1 : ℕ) : Surreal)).R⟩

theorem union_left : canonicalUnion.{u}.L = Set.range fun n : ℕ => (n : Surreal.{u}) := by
  ext x
  constructor
  · intro h
    obtain ⟨n,l,_⟩ := Set.mem_iUnion.1 h
    rw [← nat_eq] at l
    obtain ⟨i,k,rfl⟩ := ordinal_prior.1 l
    obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.1 (k.trans (Ordinal.nat_lt_omega0 _))
    exact ⟨m,(nat_eq _).symm⟩
  · rintro ⟨m,rfl⟩
    apply Set.mem_iUnion.2
    refine ⟨m,?_,nat_strict (Nat.lt_succ_self m)⟩
    dsimp
    rw [← nat_eq,← nat_eq]
    exact ordinal_prior.2 ⟨_,Nat.cast_lt.2 (Nat.lt_succ_self m),rfl⟩

theorem union_right : canonicalUnion.{u}.R = ∅ := by
  apply Set.eq_empty_of_forall_not_mem
  intro x h
  obtain ⟨n,k,l⟩ := Set.mem_iUnion.1 h
  rw [← nat_eq] at k l
  obtain ⟨i,m,rfl⟩ := ordinal_prior.1 k
  exact l.asymm (toSurreal.strictMono m)

theorem union_omega : Presents canonicalUnion.{u} (toSurreal omega0) := by
  constructor
  · constructor
    · intro y h
      rw [union_left] at h
      obtain ⟨n,rfl⟩ := h
      dsimp
      rw [← nat_eq]
      exact toSurreal.strictMono (Ordinal.nat_lt_omega0 _)
    · intro y h
      rw [union_right] at h
      exact False.elim h
  · intro y h
    rw [length_ordinal]
    by_contra! k
    obtain ⟨n,e⟩ := Ordinal.lt_omega0.1 k
    have l := le_length y
    rw [e,nat_eq] at l
    exact (h.1 _ (by rw [union_left];exact ⟨n,rfl⟩)).not_le l

theorem lost_upper (n : ℕ) (x : Surreal.{u}) (h : Between canonicalUnion x) :
    x ∉ finiteAbove n := by
  rintro ⟨_,m,l⟩
  exact l.asymm (h.1 _ (by rw [union_left]; exact ⟨m,rfl⟩))

end Dissertation.Phase2.Cuesta.Tree
