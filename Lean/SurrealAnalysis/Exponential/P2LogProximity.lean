import SurrealAnalysis.Exponential.P2RootCut

/-! If z passes all tests from an exponential subfield containing exp y,
then bounded displacements from that field control z-y to every finite order. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta
open scoped Dissertation.Phase2.Cuesta

structure Match (K : Subfield Surreal.{u}) (y z : Surreal.{u}) : Prop where
  exp_mem : ∀ a ∈ K, candidate a ∈ K
  sqrt_mem : ∀ a ∈ K, RootCut.root a ∈ K
  image_mem : candidate y ∈ K
  lower : ∀ a ∈ K, a < y → a < z
  upper : ∀ a ∈ K, y < a → z < a

variable {K : Subfield Surreal.{u}} {y z t : Surreal.{u}}

private theorem width {a b d : Surreal.{u}} (e : a-b = a*b) (u : b < d) (v : d < a)
    (small : |d| ≤ 1/4) : a-b ≤ 4*|d|^2 := by
  have h := abs_le.mp small
  have m : a*(1-d) < d := by nlinarith only [e,u,v,mul_pos (show 0 < a+1 by linarith) (sub_pos.mpr u)]
  have n : d < b*(1+d) := by nlinarith only [e,u,v,mul_pos (sub_pos.mpr v) (show 0 < 1-b by linarith)]
  have ra := le_abs_self d
  have rb := neg_le_abs d
  have l : a ≤ 2*|d| := by
    by_contra! k
    nlinarith only [k,m,h.2,ra,abs_nonneg d]
  have r : -2*|d| ≤ b := by
    by_contra! k
    nlinarith only [k,n,h.1,rb,abs_nonneg d]
  rw [e]
  rcases le_or_gt b 0 with s|s
  · nlinarith only [r,s,u,v,sq_nonneg d,sq_abs d]
  nlinarith only [l,s,u,v,sq_nonneg d,sq_abs d]

theorem Match.contract (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y)
    (d : |z-t| ≤ 1/4) :
    |z-y| < 4*|z-t|^2 ∧ ∃ s ∈ K, s ≠ y ∧ |z-s| < 4*|z-t|^2 := by
  let a := candidate y / candidate t - 1
  let b := 1 - candidate t / candidate y
  have e : a-b = a*b := by
    unfold a b
    field_simp [(exponential.1 t).ne',(exponential.1 y).ne']
    ring
  have c := brackets (log_exp_image y) (log_exp_image t) (exponential.2.1.injective.ne ne.symm)
  rw [log_exp,log_exp] at c
  have ma : t+a ∈ K := K.add_mem ht (K.sub_mem (K.div_mem h.image_mem (h.exp_mem _ ht)) K.one_mem)
  have mb : t+b ∈ K := K.add_mem ht (K.sub_mem K.one_mem (K.div_mem (h.exp_mem _ ht) h.image_mem))
  have l : t+b < y := c.1
  have r : y < t+a := c.2
  have u := h.lower _ mb l
  have v := h.upper _ ma r
  have q := width e (show b < z-t by linarith only [u]) (show z-t < a by linarith only [v]) d
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,_,ma,r.ne',abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith only [l,r,u,v,q]
  where log_exp_image (s : Surreal.{u}) : candidate (logValue (candidate s)) = candidate s := by
          rw [log_exp]

theorem Match.iterate (h : Match K y z) (n : ℕ) :
    ∀ t ∈ K, t ≠ y → |z-t| ≤ 1/4 → |z-y| < (4*|z-t|)^(n+1) := by
  induction n with
  | zero =>
    intro t ht ne d
    rw [pow_one]
    nlinarith only [(h.contract ht ne d).1,d,abs_nonneg (z-t)]
  | succ n ih =>
    intro t ht ne d
    obtain ⟨s,m,k,l⟩ := (h.contract ht ne d).2
    have g : 4*|z-s| ≤ (4*|z-t|)^2 := by linarith only [l]
    apply (ih s m k (by nlinarith only [l,d,abs_nonneg (z-t)])).trans_le
    apply (pow_le_pow_left (by positivity) g (n+1)).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (by linarith only [d]) (by omega)

end Dissertation.Phase2.Compounds.Exponential
