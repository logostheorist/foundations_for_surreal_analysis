import SurrealAnalysis.Paths.P2PathSelect

/-! Correction 189. Shifting preserves distinctness because equal shifted
derivatives would force the initial terms to have the same scale. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "Atom" => LogAtomic logValue
variable {x y z : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}
variable {P : Branch x} {Q : Branch y} {i : ℕ}
open Truncations Dissertation.GeneralRank
variable {f : Surreal.{u} → Ordinal.{u}} {A : ℕ → Branch x}

structure Bad (d : Surreal.{u} → Surreal.{u}) (A : ℕ → Branch x) : Prop where
  inj : Function.Injective A
  live : ∀ i, value d (A i) ≠ 0
  up : ∀ i j, i ≤ j → Dom (value d (A i)) (value d (A j))

theorem Bad.reindex (t : Bad d A) {g : ℕ → ℕ} (s : StrictMono g) : Bad d (A ∘ g) :=
  ⟨t.inj.comp s.injective,fun _ => t.live _,fun _ _ k => t.up _ _ (s.monotone k)⟩

theorem shift_order (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0)
    (l : Dom (Q.val 0) (P.val 0)) (v : Dom (value d P) (value d Q))
    (m : P.val 1 ∈ terms z) (n : Q.val 1 ∈ terms z) :
    Dom (value d (shiftTo P m)) (value d (shiftTo Q n)) := by
  have u := value_step h a (shiftTo P m) (fun _ => rfl)
  have w := value_step h b (shiftTo Q n) (fun _ => rfl)
  have e := right_ne_zero_of_mul (u ▸ a : P.val 0 * value d (shiftTo P m) ≠ 0)
  have k := right_ne_zero_of_mul (w ▸ b : Q.val 0 * value d (shiftTo Q n) ≠ 0)
  rw [← ind_le_ind a b,u,w,ind_mul (node_ne P 0) e,ind_mul (node_ne Q 0) k] at v
  rw [← ind_le_ind (node_ne Q 0) (node_ne P 0)] at l
  rw [← ind_le_ind e k]
  linarith only [v,l]

theorem shift_inj {R : Branch x} (h : Pre d) (a : value d P ≠ 0)
    (b : value d R ≠ 0) (l : Dom (R.val 0) (P.val 0)) (v : Dom (value d P) (value d R))
    (m : P.val 1 ∈ terms z) (n : R.val 1 ∈ terms z)
    (e : shiftTo P m = shiftTo R n) : P = R := by
  have u := value_step h a (shiftTo P m) (fun _ => rfl)
  have w := value_step h b (shiftTo R n) (fun _ => rfl)
  rw [e] at u
  have k := right_ne_zero_of_mul (w ▸ b : R.val 0 * value d (shiftTo R n) ≠ 0)
  rw [← ind_le_ind a b,u,w,ind_mul (node_ne P 0) k,ind_mul (node_ne R 0) k,
    add_le_add_iff_right,ind_le_ind (node_ne P 0) (node_ne R 0)] at v
  apply Subtype.ext
  funext i
  cases i with
  | zero => exact same_term P.property.1 R.property.1 v l
  | succ i => exact congrFun (congrArg Subtype.val e) i

theorem Bad.shift (t : Bad d A) (h : Pre d)
    (l : ∀ i j, i ≤ j → Dom ((A j).val 0) ((A i).val 0)) :
    ∃ B : ℕ → Branch (ell ((A 0).val 0)), Bad d B ∧
      ∀ j i, (B j).val i = (A j).val (i+1) := by
  have m (j : ℕ) : (A j).val 1 ∈ terms (ell ((A 0).val 0)) := by
    by_contra n
    exact missing_compare h (t.live j) (t.live 0) (i := 0)
      (fun k u => by obtain rfl := Nat.eq_zero_of_le_zero u; exact l _ _ (Nat.zero_le _))
      n (t.up _ _ (Nat.zero_le _))
  let B := fun j => shiftTo (A j) (m j)
  have aux (i j : ℕ) (k : i ≤ j) (e : B i = B j) : i = j :=
    t.inj (shift_inj h (t.live i) (t.live j) (l i j k) (t.up i j k) (m i) (m j) e)
  refine ⟨B,⟨?_,?_,fun i j k =>
    shift_order h (t.live i) (t.live j) (l i j k) (t.up i j k) (m i) (m j)⟩,fun _ _ => rfl⟩
  · intro i j e
    rcases le_total i j with k|k
    · exact aux i j k e
    exact (aux j i k e.symm).symm
  intro i q
  apply t.live i
  rw [value_step h (t.live i) (B i) (fun _ => rfl),q,mul_zero]

end Dissertation.Phase2.Paths
