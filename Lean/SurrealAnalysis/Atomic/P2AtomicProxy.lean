import SurrealAnalysis.Atomic.P2AtomicPower

/-! An entire operation agreeing with log on the double omega powers.
Use the h cut on the projected exponent and the omega cut on its value.
In the same power class one recursive slot supplies both bounds. -/
noncomputable section
universe u
namespace Dissertation.Phase2.AtomicAdmission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Compounds.Syntax Cuesta
open scoped Dissertation.Phase2.Cuesta Classical
local notation "W" => omegaMap
variable {x y z : Surreal.{u}} {A : Sides.{u}}

open GeneticLeading (M)
open Dissertation.B045 (Dom)
open Dissertation.CutReview (om_zero om_strict)
open Signs.Growth (h h_uniform)

def baseT (b : Bool) (n j : ℕ) (x : Surreal.{u}) : Surreal.{u} :=
  if 0 < e x then (if b then D j x / 2^n else n) else (if b then 2 else 0)

def optT (b c : Bool) (n : ℕ) (x t v : Surreal.{u}) : Surreal.{u} :=
  let i := if c then t else x
  let k := if c then x else t
  if Dom (e i) (e k) then (if b then v+v else v/2)
  else if b = c then (if b then v / 2^n else v * n)
  else baseT b 0 0 x

theorem base_gen (b : Bool) (n j : ℕ) :
    Generated (fun t : Inputs.{u} 3 => baseT b n j (t 0)) := by
  unfold baseT
  apply small_choose _ (.literal _)
  cases b
  · exact .literal _
  exact div_const (compose (g := Q^[j]) (a := fun t : Inputs.{u} 3 => M (t 0))
    (iter Q_generated j) (Mgen (.coord 0))) _

theorem opt_gen (b c : Bool) (n : ℕ) :
    Generated (fun t : Inputs.{u} 3 => optT b c n (t 0) (t 1) (t 2)) := by
  have l : Generated (fun t : Inputs.{u} 3 => if b then t 2+t 2 else t 2/2) := by
    cases b
    · exact div_const (.coord _) _
    exact Generated.add (.coord _) (.coord _)
  have r : Generated (fun t : Inputs.{u} 3 =>
      if b = c then (if b then t 2 / 2^n else t 2 * n) else baseT b 0 0 (t 0)) := by
    by_cases eq : b = c
    · simp only [if_pos eq]
      cases b
      · exact Generated.mul (.coord _) (.literal _)
      exact div_const (.coord _) _
    simp only [if_neg eq]
    exact base_gen _ _ _
  cases c
  · exact test_choose 0 1 l r
  exact test_choose 1 0 l r

abbrev Indices (_ : Bool) := (ℕ × ℕ) ⊕ Bool × ℕ
def ruleT (b : Bool) : Indices b → Line.{u}
  | .inl (n,j) => fixed _ (base_gen b n j)
  | .inr (c,n) => useSlot c _ (opt_gen b c n)

theorem tvals (b : Bool) :
    y ∈ vals ruleT b T x A ↔ (∃ n j, baseT b n j x = y) ∨
      ∃ c n t, t ∈ side A c ∧ optT b c n x t (T t) = y := by
  constructor
  · rintro ⟨⟨n,j⟩|⟨c,n⟩,a⟩
    · exact .inl ⟨n,j,by simpa [ruleT,termVals,fixed,triple,eq_comm] using a⟩
    exact .inr ⟨c,n,by simpa [ruleT,termVals,useSlot,triple] using a⟩
  rintro (⟨n,j,rfl⟩|⟨c,n,t,m,rfl⟩)
  · exact ⟨.inl (n,j),by simp [ruleT,termVals,fixed,triple]⟩
  refine ⟨.inr (c,n),?_⟩
  simp only [ruleT,termVals,useSlot,div_one]
  exact ⟨t,m,rfl⟩

def Bound (b : Bool) (x y : Surreal.{u}) := if b then x < y else y < x

theorem base_bound (b : Bool) (n j : ℕ) (x : Surreal.{u}) :
    Bound b (T x) (baseT b n j x) := by
  by_cases a : 0 < e x
  · cases b
    · simp only [baseT,T,a,Bound,Bool.false_eq_true,if_false,if_true]
      simpa only [om_zero,one_mul] using omega_multiple_lt (hpos (ind (e x))) n
    simp only [baseT,T,a,Bound,if_true,dyadic]
    exact omega_div_lt (small_part a j) _
  cases b <;> simp [baseT,Bound,T,a]

theorem same_bound (b : Bool) (x : Surreal.{u}) :
    Bound b (T x) (if b then T x + T x else T x / 2) := by
  cases b
  · exact half_lt_self (T_pos _)
  exact lt_add_of_pos_right _ (T_pos _)

theorem opt_bound (p : Presents A x) (b c : Bool) (n : ℕ) {t : Surreal.{u}} (m : t ∈ side A c) :
    Bound b (T x) (optT b c n x t (T t)) := by
  cases c
  · have l := (p.1.1 _ m).le
    simp only [optT,Bool.false_eq_true,if_false]
    split
    next d => rw [T_same (weak l) d]; exact same_bound _ _
    next d =>
      cases b
      · have a : 0 < e x := lt_of_not_ge (fun k =>
          d (Dissertation.B047.posDom (nonneg _) (k.trans (nonneg _))))
        obtain ⟨u,m,r⟩ := compare a l d
        simp only [Bound,Bool.false_eq_true,if_false,if_true,m]
        rw [T,if_pos a]
        exact omega_multiple_lt r _
      exact base_bound _ _ _ _
  have l := (p.1.2 _ m).le
  simp only [optT,if_true]
  split
  next d => rw [T_same d (weak l)]; exact same_bound _ _
  next d =>
    cases b
    · exact base_bound _ _ _ _
    have a : 0 < e t := lt_of_not_ge (fun k =>
      d (Dissertation.B047.posDom (nonneg _) (k.trans (nonneg _))))
    obtain ⟨u,j,r⟩ := compare a l d
    simp only [Bound,if_true,j]
    rw [T,if_pos a]
    exact omega_div_lt r _

theorem T_between (p : Presents A x) : Between (result ruleT T x A) (T x) := by
  have k (b : Bool) (y : Surreal.{u}) (m : y ∈ vals ruleT b T x A) : Bound b (T x) y := by
    rcases (tvals b).mp m with ⟨n,j,rfl⟩|⟨c,n,t,r,rfl⟩
    · exact base_bound _ _ _ _
    exact opt_bound p _ _ _ r
  exact ⟨k false,k true⟩

theorem T_uniform (p : Presents A x) : Presents (result ruleT T x A) (T x) := by
  refine ⟨T_between p,fun z hz => ?_⟩
  have lo (n : ℕ) := hz.1 _ ((tvals false).mpr (.inl ⟨n,0,rfl⟩))
  have hi (n j : ℕ) := hz.2 _ ((tvals true).mpr (.inl ⟨n,j,rfl⟩))
  have l (c : Bool) (n : ℕ) (t : Surreal.{u}) (m : t ∈ side A c) :=
    hz.1 _ ((tvals false).mpr (.inr ⟨c,n,t,m,rfl⟩))
  have r (c : Bool) (n : ℕ) (t : Surreal.{u}) (m : t ∈ side A c) :=
    hz.2 _ ((tvals true).mpr (.inr ⟨c,n,t,m,rfl⟩))
  by_cases a : 0 < e x
  swap
  · rw [T,if_neg a]
    apply first_positive.2 z
    exact ⟨fun v m => (show v = 0 from m).trans_lt (by simpa [baseT,a] using lo 0),
      fun _ m => False.elim m⟩
  have tight (m : T x / 2 < z) (n : z < T x + T x) :
      Dissertation.B060.length (T x) ≤ Dissertation.B060.length z := by
    rw [T,if_pos a] at m n ⊢
    exact (bracket m n).1
  by_cases s : StrictSides A x
  swap
  · unfold StrictSides at s
    push_neg at s
    by_cases d : ∀ v ∈ A.L, ¬ Dom (e x) (e v)
    · obtain ⟨t,m,j⟩ := s d
      have w := T_same j (weak (p.1.2 _ m).le)
      exact tight (by simpa [optT,j,w] using l true 0 t m)
        (by simpa [optT,j,w] using r true 0 t m)
    push_neg at d
    obtain ⟨t,m,j⟩ := d
    have w := T_same (weak (p.1.1 _ m).le) j
    exact tight (by simpa [optT,j,w] using l false 0 t m)
      (by simpa [optT,j,w] using r false 0 t m)
  rw [T,if_pos a]
  apply (omega_uniform (h_uniform (proj2_good p a s))).2 z
  constructor
  · rintro _ (rfl|⟨u,(rfl|⟨v,⟨t,m,b,rfl⟩,rfl⟩),n,rfl⟩)
    · simpa [baseT,a] using lo 0
    · simpa [baseT,a,om_zero] using lo n
    simpa [optT,s.1 t m,T,b] using l false n t m
  rintro _ ⟨u,(⟨v,⟨t,m,rfl⟩,rfl⟩|⟨k,rfl⟩),n,rfl⟩
  · have b := a.trans_le (mono_e (p.1.2 _ m).le)
    simpa [optT,s.2 t m,T,b] using r true n t m
  obtain ⟨j,b⟩ := root_cofinal a k
  have w := hi n j
  simp only [baseT,a,if_true,dyadic] at w
  exact w.trans_le (div_le_div_of_nonneg_right (om_strict.monotone b) (by positivity))

theorem T_generated : Generated (liftOne T.{u}) := generate ruleT T (fun _ _ => T_uniform)

theorem double_value (a : Surreal.{u}) : T (W (W a)) = W (h a) := by
  rw [T,eW (omega_pos _).le,if_pos (omega_pos _),ind_omega]

end Dissertation.Phase2.AtomicAdmission
