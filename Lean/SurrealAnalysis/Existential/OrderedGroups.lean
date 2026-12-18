import SurrealAnalysis.Existential.Cells

/-! B088. Divide the parameter in the smaller group. Keep the sign of the multiplier. -/
namespace Dissertation.ClusterG

variable {A B : Type*} [LinearOrderedAddCommGroup A] [LinearOrderedAddCommGroup B]

def DivisibleByIntegers (A : Type*) [SMul ℤ A] : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ a : A, ∃ d : A, n • d = a

theorem group_mid (div : DivisibleByIntegers A) : Interior A := by
  intro a b h
  obtain ⟨c, hc⟩ := div 2 (by decide) (a+b)
  rw [two_zsmul] at hc
  have l : a + a < c + c := by rw [hc]; exact add_lt_add_left h a
  have r : c + c < b + b := by rw [hc]; exact add_lt_add_right h b
  exact ⟨c, lt_of_not_ge (fun h' => l.not_le (add_le_add h' h')),
    lt_of_not_ge (fun h' => r.not_le (add_le_add h' h'))⟩

theorem positive_mul {n : ℤ} (hn : 0 < n) :
    StrictMono (fun x : B => n • x) := by
  intro x y h
  cases n with
  | negSucc k => simp at hn
  | ofNat k =>
    cases k with
    | zero => exact (lt_irrefl _ hn).elim
    | succ k =>
      simp only [Int.ofNat_eq_coe, natCast_zsmul]
      clear hn
      induction k with
      | zero => simpa using h
      | succ k ih => rw [succ_nsmul, succ_nsmul y]; exact add_lt_add ih h

theorem negative_mul {n : ℤ} (hn : n < 0) (x y : B) :
    n • x < n • y ↔ y < x := by
  have h := (positive_mul (B := B) (neg_pos.mpr hn)).lt_iff_lt (a := y) (b := x)
  simpa only [neg_zsmul, neg_lt_neg_iff] using h

inductive GTerm (A : Type*) where
  | param (t : A)
  | var
  | plus (p q : GTerm A)
  | neg (p : GTerm A)

def GTerm.ev (i : A →+ B) : GTerm A → B → B
  | .param t, _ => i t
  | .var, x => x
  | .plus p q, x => p.ev i x + q.ev i x
  | .neg p, x => -(p.ev i x)

theorem affine (i : A →+ B) (p : GTerm A) :
    ∃ n : ℤ, ∃ t : A, ∀ x, p.ev i x = n • x + i t := by
  induction p with
  | param t => exact ⟨0, t, by simp [GTerm.ev]⟩
  | var => exact ⟨1, 0, by simp [GTerm.ev]⟩
  | plus p q hp hq =>
    obtain ⟨m, a, hm⟩ := hp
    obtain ⟨n, b, hn⟩ := hq
    exact ⟨m+n, a+b, fun x => by
      rw [GTerm.ev, hm, hn, add_zsmul, map_add, add_add_add_comm]⟩
  | neg p hp =>
    obtain ⟨n, a, hn⟩ := hp
    exact ⟨-n, -a, fun x => by rw [GTerm.ev, hn, neg_zsmul, map_neg, neg_add]⟩

theorem group_atoms (i : A →+ B) (div : DivisibleByIntegers A) (p q : GTerm A) :
    Controlled i (fun x => p.ev i x < q.ev i x) ∧
    Controlled i (fun x => p.ev i x = q.ev i x) := by
  obtain ⟨n, t, hn⟩ := affine i (.plus p (.neg q))
  have e (x) : p.ev i x - q.ev i x = n • x + i t := by
    simpa only [GTerm.ev, sub_eq_add_neg] using hn x
  simp only [← sub_lt_zero (a := p.ev i _) (b := q.ev i _),
    ← sub_eq_zero (a := p.ev i _) (b := q.ev i _), e]
  by_cases hz : n = 0
  · simp only [hz, zero_zsmul, zero_add]
    exact ⟨⟨∅, fun _ _ _ => Iff.rfl⟩, ⟨∅, fun _ _ _ => Iff.rfl⟩⟩
  obtain ⟨d, hd⟩ := div n hz (-t)
  have h : -(i t) = n • i d := by rw [← map_neg, ← hd, map_zsmul]
  have lt (x) : n • x + i t < 0 ↔ n • x < n • i d := by
    rw [← h, ← sub_neg_eq_add, sub_lt_zero]
  have eq (x) : n • x + i t = 0 ↔ n • x = n • i d := by
    rw [add_eq_zero_iff_eq_neg, h]
  simp only [lt, eq]
  have compare (x y) (hxy : Region i {d} x y) :
      (n • x < n • i d ↔ n • y < n • i d) ∧ (n • i d < n • x ↔ n • i d < n • y) := by
    obtain ⟨l, r⟩ := hxy d (by simp)
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · simp only [negative_mul hneg]; exact ⟨l, r⟩
    · simp only [(positive_mul (B := B) hpos).lt_iff_lt]; exact ⟨r, l⟩
  exact ⟨⟨{d}, fun x y hxy => (compare x y hxy).1⟩,
    ⟨{d}, fun x y hxy => same_eq (compare x y hxy).1 (compare x y hxy).2⟩⟩

theorem group_witness [Nontrivial A] (i : A →+ B) (hi : StrictMono i)
    (div : DivisibleByIntegers A) (f : Form (GTerm A)) {b : B} (hb : Holds (GTerm.ev i) b f) :
    ∃ a, Holds (GTerm.ev (AddMonoidHom.id A)) a f := by
  obtain ⟨d, hd⟩ := exists_gt (0 : A)
  refine reflect_formula hi (group_mid div) hd ?_ (controlled_formula (group_atoms i div) f) hb
  intro p a
  induction p <;> simp_all only [GTerm.ev, AddMonoidHom.id_apply, map_add, map_neg]

theorem unscaled_example :
    (1 < 2 * (3/4 : ℚ) ∧ 2 * (3/4 : ℚ) < 2) ∧ ¬ (2 * (3/2 : ℚ) < 2) := by
  norm_num

end Dissertation.ClusterG
