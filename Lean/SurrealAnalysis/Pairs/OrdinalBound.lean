import SurrealAnalysis.Pairs.TransfiniteProduct

noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B047 Dissertation.B045.Scale Ordinal Order
open scoped NaturalOps
variable {x y : Surreal.{u}}

def mainPart (x : Surreal.{u}) := infPart (phi x)
def cap (x y : Surreal.{u}) := (mainPart x ♯ mainPart y) + omega0
def limitSupport (x : Surreal.{u}) := mainPart x + omega0

theorem absorb (a : Ordinal.{u}) : a + omega0 = infPart a + omega0 := by
  obtain ⟨n,h⟩ := Dissertation.B045.split a
  conv => lhs;rw [← h,add_assoc,principal_add_iff_add_left_eq_self.mp
      principal_add_omega0 _ (nat_lt_omega0 n)]

theorem support_lt (x : Surreal.{u}) : nu x < limitSupport x := by
  unfold limitSupport mainPart
  rw [← absorb]
  exact (nu_le_size _).trans_lt ((cut _ _).mp (count_eq x).le)

theorem product_size (x y : Surreal.{u}) : size (x*y) ≤ cap x y * nu (x*y) := by
  apply block_bound
  intro e a h
  obtain ⟨f,hf,g,hg,r⟩ := product_support (owner_active h)
  have u : phi (power e) < cap x y := by
    rw [← show scaleProduct f g = e from Scale.ext_val r,power_add]
    have t := (Scale.infinite (power f) (power g)).trans
      (nadd_le_nadd (exponent_bound hf) (exponent_bound hg))
    unfold cap mainPart
    apply (cut _ _).mp
    rwa [sum_closed (noLast _) (noLast _)]
  cases a with
  | start d => exact (off_lt h.2.1).trans u
  | term d n =>
    apply lt_of_lt_of_le (add_lt_add_left (nat_lt_omega0 n) (phi (power e)))
    rw [absorb]
    have t := (cut _ _).mpr (show phi (power e) < (mainPart x ♯ mainPart y)+omega0 from u)
    exact (add_le_add_right t omega0).trans_eq (absorb _).symm

theorem coarse (x y : Surreal.{u}) :
    phi (x*y) < cap x y * succ (nu (x*y)) := by
  rw [Ordinal.mul_succ]
  exact ((cut _ _).mp (count_eq (x*y)).symm.le).trans_le
    (add_le_add (product_size x y) (le_add_left _ _))

theorem ordinal_bound (x y : Surreal.{u}) :
    phi (x*y) < cap x y * (limitSupport x ⨳ limitSupport y) := by
  apply (coarse x y).trans_le
  apply mul_le_mul_left'
  apply succ_le_of_lt
  exact (nu_mul x y).trans_lt ((nmul_le_nmul_left (support_lt y).le _).trans_lt
    (nmul_lt_nmul_of_pos_right (support_lt x) ((Ordinal.zero_le _).trans_lt (support_lt y))))
end Dissertation.B046
