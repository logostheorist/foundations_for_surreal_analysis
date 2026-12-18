import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith

/-! B064. Choose a displacement, even when the parameterization
of the distinguished coordinate is many-to-one. -/
open Set
namespace B064
theorem avoid (a b : ℝ) (ab : a < b) (s : Set ℝ) (hs : s.Countable) :
    ∃ x ∈ Ioo a b, x ∉ s := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · obtain ⟨x,l,r⟩ := exists_between ab
    exact ⟨x,⟨l,r⟩,by simp⟩
  obtain ⟨f,hf⟩ := hs.exists_eq_range h
  let D := {p : ℝ × ℝ // p.1 < p.2}
  have step (n : ℕ) (p : D) : ∃ q : D,
      p.val.1 < q.val.1 ∧ q.val.2 < p.val.2 ∧ (f n < q.val.1 ∨ q.val.2 < f n) := by
    obtain ⟨m,l,r⟩ := exists_between p.property
    rcases le_total (f n) m with w|w
    · obtain ⟨u,mu,ur⟩ := exists_between r
      obtain ⟨v,uv,vr⟩ := exists_between ur
      exact ⟨⟨(u,v),uv⟩,l.trans mu,vr,Or.inl (w.trans_lt mu)⟩
    · obtain ⟨v,lv,vm⟩ := exists_between l
      obtain ⟨u,lu,uv⟩ := exists_between lv
      exact ⟨⟨(u,v),uv⟩,lu,vm.trans r,Or.inr (vm.trans_le w)⟩
  choose g hg using step
  let p : ℕ → D := Nat.rec ⟨(a,b),ab⟩ g
  let l (n : ℕ) := (p n).val.1
  let r (n : ℕ) := (p n).val.2
  have asc : StrictMono l := strictMono_nat_of_lt_succ fun n => (hg n (p n)).1
  have desc : StrictAnti r := strictAnti_nat_of_succ_lt fun n => (hg n (p n)).2.1
  have lr (i j : ℕ) : l i ≤ r j :=
    (asc.monotone (le_max_left i j)).trans
      ((p (max i j)).property.le.trans (desc.antitone (le_max_right i j)))
  let x := sSup (range l)
  have xr (j : ℕ) : x ≤ r j :=
    csSup_le (range_nonempty l) (by rintro _ ⟨i,rfl⟩; exact lr i j)
  have lx (i : ℕ) : l i ≤ x :=
    le_csSup (show BddAbove (range l) from
      ⟨r 0,by rintro _ ⟨j,rfl⟩; exact lr j 0⟩) (mem_range_self _)
  refine ⟨x,⟨(asc Nat.zero_lt_one).trans_le (lx 1),(xr 1).trans_lt (desc Nat.zero_lt_one)⟩,?_⟩
  rw [hf]
  rintro ⟨n,hn⟩
  rcases (hg n (p n)).2.2 with lo|hi
  · exact (lo.trans_le (lx (n+1))).ne hn
  · exact ((xr (n+1)).trans_lt hi).ne hn.symm

theorem displacement (a b : ℝ) (ab : a < b) {k : ℕ} (w : ℝ → ℝ)
    (z : Fin k → ℝ → ℝ) (T : ℝ)
    (ray : ∃ R, ∀ x > R, ∃ t > T, w t = x)
    (fibres : ∀ j (n : ℕ), {t | T < t ∧ z j t = n}.Finite) :
    ∃ t > T, (∀ j (m : ℕ), z j t ≠ m) ∧ ∃ n : ℕ, a < n - w t ∧ n - w t < b := by
  obtain ⟨R,hr⟩ := ray
  obtain ⟨n,hn⟩ := exists_nat_gt (R + b)
  let bad := ⋃ j, ⋃ m : ℕ, {t | T < t ∧ z j t = m}
  have small : bad.Countable :=
    countable_iUnion fun j => countable_iUnion fun m => (fibres j m).countable
  obtain ⟨x,⟨l,r⟩,good⟩ := avoid (n-b) (n-a) (by linarith) _ (small.image w)
  obtain ⟨t,ht,wt⟩ := hr x (by linarith)
  refine ⟨t,ht,?_,n,by linarith,by linarith⟩
  exact fun j m e => good ⟨t,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨m,ht,e⟩⟩,wt⟩

variable {K : Type*} [LinearOrderedField K]

def laws (P U : K → K) : Prop :=
  (∀ t, t / (1+t^2) < U t) ∧
  (∀ x y, P x * P y * (y-x) * U (1-4*(y-x)^2) = 0)

theorem disjoint (P U : K → K) (h : laws P U) (w p q : K)
    (hp : P p = 1) (hq : P q = 1) (l : 0 < p-w) (m : p-w < 1/4)
    (n : 1/4 < q-w) (r : q-w < 1/2) : False := by
  have pos : 0 < q-p := by linarith
  have small : 0 < 1-4*(q-p)^2 := by
    nlinarith [mul_pos (show 0 < 1-2*(q-p) by linarith) (show 0 < 1+2*(q-p) by linarith)]
  have u := lt_trans (div_pos small (by nlinarith [sq_nonneg (1-4*(q-p)^2)])) (h.1 _)
  have e := h.2 p q
  rw [hp,hq,one_mul,one_mul] at e
  exact (mul_pos pos u).ne' e

open Classical in
noncomputable def mark (d x : K) : K := if ∃ n : ℕ, x = n then d else 0
noncomputable def step (x : K) : K := if x < 0 then 0 else 1

theorem scaled (d : K) (hd : 0 < d) :
    laws (mark d) step ∧ mark d 0 = d ∧
    ∀ (x : K) (n : ℕ), step (x-n) * step (n-x) - 1 < mark d x := by
  classical
  have nonneg (x : K) : 0 ≤ mark d x := by unfold mark; split <;> simp [hd.le]
  refine ⟨⟨?_,?_⟩,by simp [mark,show ∃ n : ℕ, (0 : K) = n from ⟨0,by simp⟩],?_⟩
  · intro t
    have a : 0 < 1+t^2 := by nlinarith [sq_nonneg t]
    rw [div_lt_iff₀ a]
    unfold step
    split
    · simpa
    · nlinarith [sq_nonneg (t-1)]
  · intro x y
    unfold mark
    split
    next hx =>
      split
      next hy =>
        obtain ⟨m,rfl⟩ := hx
        obtain ⟨n,rfl⟩ := hy
        rcases lt_trichotomy m n with l|e|r
        · have a : (m : K)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt l)
          rw [step,if_pos (by nlinarith),mul_zero]
        · simp [e]
        · have a : (n : K)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt r)
          rw [step,if_pos (by nlinarith),mul_zero]
      next => simp
    next => simp
  · intro x n
    rcases lt_trichotomy x (n : K) with l|e|r
    · rw [step,if_pos (by linarith),zero_mul]
      linarith [nonneg x]
    · subst x
      simpa [step,mark,show ∃ m : ℕ, (n : K) = m from ⟨n,rfl⟩] using hd
    · rw [show step ((n : K)-x) = 0 from if_pos (by linarith),mul_zero]
      linarith [nonneg x]

theorem incompatible_constants (P : K → K) (a : P 0 = 1) (b : P 0 = 2) : False := by
  linarith
end B064
