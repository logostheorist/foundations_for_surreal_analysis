import SurrealAnalysis.RecursiveBounds.CofinalOptions
import SurrealAnalysis.Uniformity.Coordinates

/-! The M+2 estimate is attained on actual surreal cuts, counting the
primitive symbols separately. The gates are applied to -f(v), so positive
outputs cannot trigger another gate by plain composition. -/
noncomputable section
universe u
namespace Dissertation.SurdReview.Sharp
open Ordinal Dissertation.B060
local notation "ι" => Ordinal.toSurreal

def c (n : ℕ) : Ordinal.{u} := (phi (omega0+1))^[n] (phi omega0 0)
def topHeight : Ordinal.{u} := phi ((omega0+1)+1) 0

theorem step (n : ℕ) : c (n+1) = phi (omega0.{u}+1) (c n) :=
  Function.iterate_succ_apply' _ _ _

theorem fixed (n : ℕ) : eps (c.{u} n) = c n := by
  cases n with
  | zero => exact phi_fixed one_lt_omega0 0
  | succ n => rw [step]; exact phi_fixed (one_lt_omega0.trans (Order.lt_succ _)) _

theorem seed_lt : c.{u} 0 < phi (omega0+1) 0 :=
  ((phi_normal omega0).strictMono (phi_pos (Ordinal.succ_pos omega0) 0)).trans_eq
    (phi_fixed (Order.lt_succ omega0) _)

theorem strict : StrictMono c.{u} := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    rw [step]
    exact seed_lt.trans_le ((phi_normal _).monotone (Ordinal.zero_le _))
  | succ n ih =>
    rw [step (n+1),step n]
    exact (phi_normal _).strictMono (by rwa [← step])

theorem cofinal : (⨆ n : ℕ, c.{u} n) = topHeight := by
  have e : phi (omega0+1) topHeight.{u} = topHeight :=
    phi_fixed (Order.lt_succ _) _
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
  · induction n with
    | zero => exact seed_lt.le.trans (phi_index_mono 0 (Order.le_succ _))
    | succ n ih => rw [step]; exact ((phi_normal _).monotone ih).trans_eq e
  unfold c
  rw [iSup_iterate_eq_nfp]
  let T := nfp (phi (omega0.{u}+1)) (phi omega0 0)
  have hf : ∀ b, ∀ _ : b < (omega0+1)+1, phi b T ≤ T := by
    intro b hb
    rw [Ordinal.add_one_eq_succ] at hb
    exact (phi_index_mono T (Order.lt_succ_iff.mp hb)).trans_eq
      ((phi_normal _).nfp_fp _)
  obtain ⟨a,ha⟩ := (le_iff_derivBFamily.{u,u} (o := (omega0+1)+1)
    (f := fun i _ => phi i) (fun i _ => phi_normal i)).mp hf
  have h : phi ((omega0+1)+1) a = T := by
    rw [phi_nonzero (a := (omega0+1)+1) (Ordinal.succ_pos _).ne']
    exact ha
  exact ((phi_normal _).monotone (Ordinal.zero_le a)).trans_eq h

def gate (n : ℕ) (b : Ordinal.{u}) (x : Surreal.{u}) : Surreal.{u} :=
  if ι (c n) ≤ -x then ι b else 0

theorem gate_rank (n : ℕ) {b : Ordinal.{u}} (h : b ≤ c (n+1)) :
    VR (gate n b) ≤ ↑omega0 := by
  apply vr_le_of_bound
  intro g x hx
  unfold gate
  split
  next l =>
    have v := l.trans (le_length (-x))
    rw [length_neg] at v
    have lt : c n < g := (phi_normal 1).strictMono.lt_iff_lt.mp
      ((fixed n).trans_lt ((toSurreal.le_iff_le.mp v).trans_lt hx))
    apply (rho_le_length _).trans_lt
    rw [length_ordinal]
    exact h.trans_lt ((step n).trans_lt ((phi_normal _).strictMono lt))
  next => rw [rho_zero]; exact phi_pos (Ordinal.succ_pos _) _

/-- A gate of amplitude b can itself be adjoined by smaller gates,
without naming b as a constant. The test has values zero and one. -/
theorem gate_cut (n : ℕ) (b : Ordinal.{u}) (x : Surreal.{u}) :
    Presents ⟨{z | ∃ a < b, z = gate n a x + (if ι (c n) ≤ -x then 0 else -1)}, ∅⟩
      (gate n b x) := by
  by_cases e : ι (c n) ≤ -x
  · refine ⟨⟨?_,by simp⟩,?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      simpa only [gate,if_pos e,add_zero] using toSurreal.strictMono ha
    · intro z hz
      rw [gate,if_pos e,length_ordinal]
      by_contra! l
      have hz' := hz.1 _ ⟨length z,l,rfl⟩
      rw [gate,if_pos e,if_pos e,add_zero] at hz'
      exact hz'.not_le (le_length z)
  · refine ⟨⟨?_,by simp⟩,?_⟩
    · rintro _ ⟨a,_,rfl⟩
      simp [gate,e]
    · intro z _
      rw [gate,if_neg e,length_zero]
      exact Ordinal.zero_le _

def rung (x : Surreal.{u}) (n : ℕ) : Ordinal.{u} :=
  if n = 0 ∨ ι (n:Ordinal.{u}) ≤ x then Order.succ (c n) else 0

def level (x : Surreal.{u}) := ⨆ n, rung x n

def f (x : Surreal.{u}) := ι (level x)

theorem reached (x : Surreal.{u}) (n : ℕ) (h : n = 0 ∨ ι (n:Ordinal.{u}) ≤ x) :
    c n < level x := by
  unfold level
  apply Order.succ_le_iff.mp
  simpa only [rung,if_pos h] using Ordinal.le_iSup (rung x) n

def option (x y : Surreal.{u}) (n : ℕ) :=
  if ι ((n+1:ℕ):Ordinal.{u}) ≤ x then gate n (c (n+1)) (-f y) else 0

def output (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | z = ι (c 0) ∨ ∃ n, ∃ y ∈ A.L, z = option x y n},∅⟩

/-- Valid for every set representation, including empty input sides. -/
theorem recursive_cut {x : Surreal.{u}} {A : Sides.{u}} (p : Presents A x) :
    Presents (output x A) (f x) := by
  refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
  · rintro _ (rfl|⟨n,y,_,rfl⟩)
    · exact toSurreal.strictMono (reached x 0 (.inl rfl))
    have pos := (B049.nonneg _).trans_lt (toSurreal.strictMono (reached x 0 (.inl rfl)))
    unfold option
    split
    next h =>
      unfold gate
      split
      · exact toSurreal.strictMono (reached x _ (.inr h))
      · exact pos
    next => exact pos
  · intro z hz
    rw [f,length_ordinal]
    apply Ordinal.iSup_le
    intro n
    unfold rung
    split
    next h =>
      apply Order.succ_le_iff.mpr
      apply toSurreal.lt_iff_lt.mp
      refine lt_of_lt_of_le (hz.1 _ ?_) (le_length z)
      cases n with
      | zero => exact .inl rfl
      | succ n =>
        have hx := h.resolve_left (Nat.succ_ne_zero _)
        have lt : (n:Ordinal.{u}) < length x :=
          (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le
            (toSurreal.le_iff_le.mp (hx.trans (le_length x)))
        have ex : ∃ y ∈ A.L, ι (n:Ordinal.{u}) ≤ y := by
          by_contra! bad
          have u := p.2 _ ⟨bad,fun r hr =>
            (lt_ordinal_of_length_lt (x := ι (n:Ordinal.{u}))
              (by rw [length_ordinal]; exact Nat.cast_lt.mpr (Nat.lt_succ_self n))).trans
              (hx.trans_lt (p.1.2 r hr))⟩
          rw [length_ordinal] at u
          exact lt.not_le u
        obtain ⟨y,hy,le⟩ := ex
        have ge : ι (c n) ≤ f y := toSurreal.monotone (reached y n (.inr le)).le
        exact .inr ⟨n,y,hy,by rw [option,if_pos hx,gate,neg_neg,if_pos ge]⟩
    next => exact Ordinal.zero_le _

theorem plateau : level (ι omega0.{u}) = topHeight := by
  rw [← cofinal]
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n =>
    (reached _ n (.inr (toSurreal.monotone (nat_lt_omega0 n).le))).le)
  unfold rung
  split
  · exact (Order.succ_le_iff.mpr (strict (Nat.lt_succ_self n))).trans (Ordinal.le_iSup c.{u} n.succ)
  · exact Ordinal.zero_le _

theorem sharp : VR f.{u} = ↑(((omega0.{u}+1)+1)) := by
  have hi : ∀ x : Surreal.{u}, level x ≤ topHeight := by
    intro x
    rw [← cofinal]
    apply Ordinal.iSup_le
    intro n
    unfold rung
    split
    · exact (Order.succ_le_iff.mpr (strict (Nat.lt_succ_self n))).trans (Ordinal.le_iSup c.{u} n.succ)
    · exact Ordinal.zero_le _
  have bound : Bound f.{u} ((omega0+1)+1) := by
    intro g x _
    apply (rho_le_length _).trans_lt
    rw [f,length_ordinal]
    apply (hi x).trans_lt
    exact ((phi_normal _).strictMono (phi_pos (Ordinal.succ_pos _) g)).trans_eq
      (phi_fixed (Order.lt_succ _) g)
  apply vr_eq_of_bound_and_witness (gamma := 0) bound
  apply rank_eq_of_least
  refine ⟨bound 0,?_⟩
  intro b hb
  by_contra! lt
  have l : omega0.{u} < eps 0 := by
    simpa only [opow_one,eps_omega_fixed] using
      (isNormal_opow one_lt_omega0).strictMono (one_lt_phi (a := 1) zero_lt_one (0:Ordinal.{u}))
  have test := length_lt_of_rho_lt (height_fixed _ _) (hb (ι omega0) (by rwa [length_ordinal]))
  rw [f,length_ordinal,plateau] at test
  exact test.not_le (phi_index_mono 0 (Order.succ_le_iff.mpr lt))

end Dissertation.SurdReview.Sharp

namespace Dissertation.SurdReview
open Ordinal Dissertation.B060

/-- Uniform VR control of the evaluated options themselves, as opposed
to control of the symbols from which the expressions are built. -/
def OptionBound (L R : Surreal.{u} → Type u) (l : ∀ x, L x → Surreal.{u})
    (r : ∀ x, R x → Surreal.{u}) (m : Ordinal.{u}) :=
  ∀ g x, length x < eps g →
    (∀ i, rho (l x i) < phi (m+1) g) ∧ (∀ j, rho (r x j) < phi (m+1) g)

variable {I : Type u} {G : I → Surreal.{u} → Surreal.{u}} {f : Surreal.{u} → Surreal.{u}}

theorem direct_bound (o : Options G f) {m : Ordinal.{u}}
    (h : OptionBound o.L o.R o.left o.right m) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑(m+1) := by
  refine ⟨(bridge _).1,(uniform_iff _ _).mpr ?_⟩
  intro g x hx
  have t : IsLimit (phi ((m+1)+1) g) := by
    have e := height_fixed (m+1) g
    have p := phi_pos (Ordinal.succ_pos (m+1)) g
    rw [← e]
    exact isLimit_opow_left isLimit_omega0 p.ne'
  let a := Order.succ (length x)
  obtain ⟨l,r⟩ := h a x ((Order.lt_succ _).trans_le (phi_normal 1).le_apply)
  have b := birth_of_simplest (o.left x) (o.right x) (f x)
    (fun i j => (o.lt x i).trans (o.gt x j)) (o.simple x) (phi (m+1) a)
    (fun i => length_lt_of_rho_lt (height_fixed _ _) (l i))
    (fun j => length_lt_of_rho_lt (height_fixed _ _) (r j))
  exact b.trans_lt (((phi_normal _).strictMono (t.succ_lt hx)).trans_eq
    (phi_fixed (Order.lt_succ (m+1)) g))

theorem direct_necessity (o : Options G f) {m : Ordinal.{u}}
    (h : OptionBound o.L o.R o.left o.right m) (eq : VR f = ↑(m+1)) :
    ∃ g x, length x < eps g ∧ length (f x) = phi (m+1) g ∧
      ∀ d < phi (m+1) g, (∃ i, d < rho (o.left x i)) ∨ (∃ j, d < rho (o.right x j)) := by
  have bad : ¬ Bound f m := by
    rw [← vr_le_iff_bound,eq,WithTop.coe_le_coe]
    exact (Order.lt_succ _).not_le
  unfold Bound PartialBound at bad
  push_neg at bad
  obtain ⟨g,x,hx,k⟩ := bad
  have e := height_fixed m g
  have m0 := phi_pos (Ordinal.succ_pos m) g
  obtain ⟨l,r⟩ := h g x hx
  have cut := birth_of_simplest (o.left x) (o.right x) (f x)
    (fun i j => (o.lt x i).trans (o.gt x j)) (o.simple x)
  have hi := cut _ (fun i => length_lt_of_rho_lt e (l i))
    (fun j => length_lt_of_rho_lt e (r j))
  have same := hi.antisymm (k.trans (rho_le_length _))
  refine ⟨g,x,hx,same,?_⟩
  intro d hd
  by_contra! lo
  have limit : IsLimit (phi (m+1) g) := by
    rw [← e]
    exact isLimit_opow_left isLimit_omega0 m0.ne'
  have u : d < omega0 ^ Order.succ d :=
    (Order.lt_succ _).trans_le (isNormal_opow one_lt_omega0).le_apply
  have v := cut _ (fun i => below_power.mp ((lo.1 i).trans_lt u))
    (fun j => below_power.mp ((lo.2 j).trans_lt u))
  exact ((isNormal_opow one_lt_omega0).strictMono (limit.succ_lt hd)).not_le
    (e.trans_le (same.symm.trans_le v))

end Dissertation.SurdReview
