import SurrealAnalysis.ExponentTheory.P2WitnessScheme
import SurrealAnalysis.Limits.Continuity

/-! Direct semantic consequences of the actual sentences. For ordered
fields, use the supplied interpretation of E and W. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language Dissertation.Limits

variable {table : L.Theory} {caps : Set (T Empty)} {K : Type u} [LinearOrderedField K] [Ops K]

theorem test {M : Type*} [L.Structure M] (p : M ⊨ T₀ table caps)
    (i : Index table caps) :
    ∀ x : Fin (block i).params → M, ∃ y, Sat (block i) x y :=
  (sentence_iff _).mp ((Theory.model_iff _).mp p _ ⟨i,rfl⟩)

theorem exp_law (p : K ⊨ T₀ table caps) (a b : K) :
    Ops.E (a+b) = Ops.E a * Ops.E b ∧ 0 < Ops.E a ∧ a < Ops.E a ∧
      (a < b → Ops.E a < Ops.E b) := by
  obtain ⟨_,r⟩ := test p .expLaw (![a,b] : Fin 2 → K)
  simp only [Sat,block,Formula.realize_inf,Formula.realize_imp,run_eq,run_lt,run_zero,
    run_exp,run_times,run_plus,x,Term.realize_var,Sum.elim_inl] at r
  exact ⟨r.1.1.1,r.1.1.2,r.1.2,r.2⟩

theorem exp_onto (p : K ⊨ T₀ table caps) (a : K) (q : 0 < a) : ∃ b, Ops.E b = a := by
  obtain ⟨b,r⟩ := test p .onto (fun _ => a)
  simp only [Sat,block,Formula.realize_imp,run_eq,run_lt,run_zero,
    run_exp,x,y,Term.realize_var,Sum.elim_inl,Sum.elim_inr] at r
  exact ⟨_,r q⟩

theorem exp_strict (p : K ⊨ T₀ table caps) : StrictMono (Ops.E (K := K)) :=
  fun a b => (exp_law p a b).2.2.2

theorem units (p : K ⊨ T₀ table caps) :
    Ops.E (0 : K) = 1 ∧ Ops.W (0 : K) = 1 := by
  obtain ⟨_,r⟩ := test p .zero (fun _ => 0)
  simp only [Sat,block,Formula.realize_inf,run_eq,run_om,run_exp,run_zero,run_one] at r
  exact r

theorem om_law (p : K ⊨ T₀ table caps) (a b : K) :
    Ops.W (a+b) = Ops.W a * Ops.W b ∧ (a < b → Ops.W a < Ops.W b) := by
  obtain ⟨_,r⟩ := test p .omegaLaw (![a,b] : Fin 2 → K)
  simp only [Sat,block,Formula.realize_inf,Formula.realize_imp,run_eq,run_lt,
    run_om,run_times,run_plus,x,Term.realize_var,Sum.elim_inl] at r
  exact r

theorem om_pos (p : K ⊨ T₀ table caps) : ∀ a : K, 0 < Ops.W a :=
  omega_positive (units p).2 (fun a b => (om_law p a b).1) (fun a b => (om_law p a b).2)

theorem om_jump (p : K ⊨ T₀ table caps) (a b : K) (q : a < b) (n : ℕ) :
    Ops.W a * n < Ops.W b := by
  obtain ⟨_,r⟩ := test p (.separation n) (![a,b] : Fin 2 → K)
  simp only [Sat,block,Formula.realize_imp,run_lt,run_om,run_times,run_numer,
    x,Term.realize_var,Sum.elim_inl] at r
  exact r q

theorem pointwise (p : K ⊨ T₀ table caps) (a : K) (q : 0 < a) :
    ∀ r : K, 0 < r → ∃ z, Works Ops.W a z r := by
  intro r h
  obtain ⟨z,b⟩ := test p .approximate (![a,r] : Fin 2 → K)
  simp only [Sat,block,C,Formula.realize_imp,Formula.realize_inf,run_lt,run_zero,run_neg,
    run_om,run_times,x,y,Term.realize_var,Sum.elim_inl,Sum.elim_inr] at b
  exact ⟨_,fun _ => b ⟨q,h⟩⟩

theorem simultaneous (p : K ⊨ T₀ table caps) (t : K ⊨ tau) (a : K) (q : 0 < a) :
    ∃! z, ∀ r, Works Ops.W a z r := by
  obtain ⟨b,h⟩ := tau_iff.mp t a
  have add := fun x y => (om_law p x y).1
  have w := (normalized add (om_pos p) q b).mp (h q.ne')
  exact ⟨_,w,fun _ k => unique_common add (om_pos p) q k w⟩

theorem continuous (p : K ⊨ T₀ table caps) (a : K) : AtPoint Ops.E a :=
  exp_continuous (fun x => (exp_law p x x).2.1) (exp_strict p) (exp_onto p) a

theorem discontinuous (p : K ⊨ T₀ table caps) (a : K) : ¬ AtPoint Ops.W a :=
  consequence_19 (fun _ h => exists_between h) (units p).2 (fun x y => (om_law p x y).1)
    (fun x y => (om_law p x y).2) (fun x y l => by simpa using om_jump p x y l 2) a

omit [Ops K] in
theorem endpoint {F : K → K} (m : StrictMono F) (a : K) :
    AtPoint F a ↔ ∀ s > 0, ∃ t > 0, F a - s < F (a-t) ∧ F (a+t) < F a+s := by
  constructor
  · intro h s hs
    obtain ⟨t,g,b⟩ := h s hs
    have q := half_lt_self g
    have l := half_pos g
    have lo := b (a-t/2) (by rwa [sub_sub_cancel,abs_of_pos l])
    have hi := b (a+t/2) (by rwa [abs_sub_comm,add_sub_cancel_left,abs_of_pos l])
    exact ⟨_,l,sub_lt_comm.mp (abs_sub_lt_iff.mp lo).1,
      sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp hi).2⟩
  · intro h s hs
    obtain ⟨t,g,b,k⟩ := h s hs
    refine ⟨t,g,fun y v => ?_⟩
    obtain ⟨l,r⟩ := abs_sub_lt_iff.mp v
    exact abs_sub_lt_iff.mpr ⟨sub_lt_comm.mp (b.trans (m (sub_lt_comm.mp l))),
      sub_lt_iff_lt_add'.mpr ((m (sub_lt_iff_lt_add'.mp r)).trans k)⟩

theorem jump_display (p : K ⊨ T₀ table caps) (a t : K) (h : 0 < t) :
    ∃ b, a < b ∧ b < a+t ∧ 2*Ops.W a < Ops.W b := by
  have l := lt_add_of_pos_right a (half_pos h)
  exact ⟨_,l,add_lt_add_left (half_lt_self h) _,
    by simpa only [Nat.cast_ofNat,mul_comm] using om_jump p _ _ l 2⟩



def expEndpoints : Matrix L :=
  let a : Input 2 1 := x 0
  let s : Input 2 1 := x 1
  let t : Input 2 1 := y 0
  ⟨2,1,(lt zero s).imp (lt zero t ⊓ (lt (plus (exp a) (neg s)) (exp (plus a (neg t))) ⊓
    lt (exp (plus a t)) (plus (exp a) s)))⟩

def omegaJump : Matrix L :=
  let a : Input 2 1 := x 0
  let t : Input 2 1 := x 1
  let b : Input 2 1 := y 0
  ⟨2,1,(lt zero t).imp (lt a b ⊓ (lt b (plus a t) ⊓
    lt (times (numer 2) (om a)) (om b)))⟩

theorem display_ae : IsAE (sentence expEndpoints) ∧ IsAE (sentence omegaJump) := by
  constructor
  all_goals
    refine ⟨_,?_,rfl⟩
    exact (lt_qf _ _).imp ((lt_qf _ _).inf ((lt_qf _ _).inf (lt_qf _ _)))

theorem displays (p : K ⊨ T₀ table caps) :
    K ⊨ sentence expEndpoints ∧ K ⊨ sentence omegaJump := by
  constructor
  · apply (sentence_iff _).mpr
    intro v
    change Fin 2 → K at v
    by_cases h : 0 < v 1
    · obtain ⟨t,q,r,s⟩ := (endpoint (exp_strict p) _).mp (continuous p (v 0)) _ h
      refine ⟨fun _ => t,?_⟩
      simp only [Sat,expEndpoints,Formula.realize_imp,Formula.realize_inf,run_lt,run_zero,
        run_plus,run_neg,run_exp,x,y,Term.realize_var,Sum.elim_inl,Sum.elim_inr,← sub_eq_add_neg]
      exact fun _ => ⟨q,r,s⟩
    refine ⟨fun _ => 0,?_⟩
    simp [Sat,expEndpoints,x,Term.realize_var,h]
  · apply (sentence_iff _).mpr
    intro v
    change Fin 2 → K at v
    by_cases h : 0 < v 1
    · obtain ⟨b,q,r,s⟩ := jump_display p (v 0) _ h
      refine ⟨fun _ => b,?_⟩
      simp only [Sat,omegaJump,Formula.realize_imp,Formula.realize_inf,run_lt,run_zero,
        run_plus,run_times,run_om,run_numer,Nat.cast_ofNat,x,y,Term.realize_var,
        Sum.elim_inl,Sum.elim_inr]
      exact fun _ => ⟨q,r,s⟩
    refine ⟨fun _ => 0,?_⟩
    simp [Sat,omegaJump,x,Term.realize_var,h]

theorem recovery_test {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : I → L.Substructure K) (inc : Monotone D) (cover : ∀ t, ∃ i, t ∈ D i)
    {a : K} (p : 0 < a) (moves : ¬∃ z, EventuallyWorks D a z)
    (S : L.Theory) (ae : ∀ σ ∈ S, IsAE σ)
    (models : ∀ i, (D i) ⊨ T₀ table caps ∪ S) :
    ¬ (K ⊨ T₀ table caps ∪ S → K ⊨ tau) := by
  have dir : Directed (· ≤ ·) D := fun i j => by
    obtain ⟨k,q,r⟩ := exists_ge_ge i j
    exact ⟨k,inc q,inc r⟩
  have m := directed_union D dir cover _ (fun _ e => Or.elim e (theory_ae _) (ae _)) models
  have t : K ⊨ T₀ table caps := (Theory.model_iff _).mpr
    (fun σ h => (Theory.model_iff _).mp m σ (.inl h))
  intro q
  obtain ⟨z,h,_⟩ := simultaneous t (q m) _ p
  exact moves ⟨z,(stabilizes D inc cover _ _).mpr h⟩

end Dissertation.Phase2.Witness.Omega
