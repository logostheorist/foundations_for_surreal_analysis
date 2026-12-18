import SurrealAnalysis.Paths.P2BMBase
import SurrealAnalysis.Tameness.P2LevelTests

/-! B233. Consequences of the named surreal derivation laws.
The path construction and verification of those laws are separate. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue

open LevelTests
variable {D : Surreal.{u} → Surreal.{u}} (h : Derivation D)
include h
theorem Derivation.add (a b : Surreal.{u}) : D (a+b) = D a + D b := by
  apply mul_left_cancel₀ (exponential.1 (a+b)).ne'
  rw [← h.compatible,addition,h.leibniz,h.compatible,h.compatible]
  ring

theorem Derivation.nat (n : ℕ) : D n = 0 :=
  (h.kernel _).mpr ⟨n,map_natCast _ n⟩

theorem Derivation.pos {x : Surreal.{u}} (p : ∀ n : ℕ, (n : Surreal) < x) :
    0 < D x := h.positive _ (fun n => by rw [low_nat]; exact p n)

theorem Derivation.nonconstant (w : Surreal.{u}) (p : ∀ n : ℕ, (n : Surreal) < w) :
    ¬ Constant D := fun c => (h.pos p).ne ((h.nat 0).symm.trans (c _ _))

/-- Any completion containing the gap above the naturals suffices. -/
theorem Derivation.not_tame {E : Type v} [LinearOrder E] (e : Surreal.{u} ↪o E)
    (z : E) (gap : IsLUB (Set.range fun n : ℕ => e n) z)
    (w : Surreal.{u}) (p : ∀ n : ℕ, (n : Surreal) < w) :
    ¬ Tame e (fun _ : Unit => D) := by
  have below (n : ℕ) : e n < z :=
    (e.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n))).trans_le (gap.1 ⟨n+1,rfl⟩)
  have miss : z ∉ Set.range e := by
    rintro ⟨s,rfl⟩
    apply (e.strictMono (sub_lt_self s zero_lt_one)).not_le
    apply gap.2
    rintro _ ⟨n,rfl⟩
    apply e.monotone
    rw [le_sub_iff_add_le,← Nat.cast_succ]
    exact (e.lt_iff_lt.mp (below _)).le
  intro test
  obtain ⟨a,b,l,_,sign,_⟩ := ((test ()).resolve_left (h.nonconstant w p)) z miss 0
  obtain ⟨n,t⟩ : ∃ n : ℕ, a < (n : Surreal) := by
    by_contra! q
    exact l.not_le (gap.2 (by rintro _ ⟨n,rfl⟩; exact e.monotone (q n)))
  exact sign.elim (fun u => (u _ ⟨t,below n⟩).ne (h.nat n).symm)
    (fun u => (u _ ⟨t,below n⟩).ne (h.nat n))

theorem Derivation.not_strong {E : Type v} [LinearOrder E] (e : Surreal.{u} ↪o E)
    (w : Surreal.{u}) (p : ∀ n : ℕ, (n : Surreal) < w) :
    ¬ Strong e (fun _ : Unit => D) := by
  intro test
  obtain ⟨m,b,start,stop,cells⟩ := ((test ()).resolve_left (h.nonconstant w p)) _ w (p 0) 0
  have bound (i : ℕ) (l : i ≤ m) : b i ≤ e i := by
    induction i with
    | zero => exact start.le
    | succ i ih =>
      have left := (ih (Nat.le_of_succ_le l)).trans_lt
        (e.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self i)))
      apply le_of_not_gt
      intro right
      exact (cells i l).2.elim (fun u => (u _ ⟨left,right⟩).ne (h.nat _).symm)
        (fun u => (u _ ⟨left,right⟩).ne (h.nat _))
  exact (e.strictMono (p m)).not_le (stop ▸ bound m le_rfl : e w ≤ e m)

theorem Derivation.no_sup (w : Surreal.{u}) (p : ∀ n : ℕ, (n : Surreal) < w) :
    ¬ SupProperty (fun _ : Unit => D) := by
  intro test
  have mem (n : ℕ) : (n : Surreal.{u}) ∈ LevelTests.level D (-1) w 0 false :=
    ⟨(neg_lt_zero.mpr zero_lt_one).trans_le (Nat.cast_nonneg _),p n,(h.nat n).le⟩
  rcases test () (-1) w (mem 0 |>.1.trans (p 0)) 0 false with empty|⟨⟨s,lub⟩,_⟩
  · exact (Set.nonempty_of_mem (mem 0)).ne_empty empty
  apply (sub_lt_self s zero_lt_one).not_le
  apply lub.2
  intro x hx
  obtain ⟨n,t⟩ : ∃ n : ℕ, x ≤ n := by
    by_contra! q
    exact (h.pos q).not_le hx.2.2
  exact t.trans (by rw [le_sub_iff_add_le,← Nat.cast_succ]; exact lub.1 (mem _))

end Dissertation.Phase2.Paths
