import SurrealAnalysis.Pairs.Convolution
noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045 Dissertation.B045.Scale Ordinal Order
open Dissertation.B060 (length)
open scoped NaturalOps Classical
variable {x y : Surreal.{u}} {e f : Scale.{u}} {s t : ℕ → Scale.{u}}

theorem single (e f : Scale.{u}) :
    coeff e.val f = if e = f then 1 else 0 := by
  have h := term_coeff e.val e f
  by_cases eq : e = f
  · subst f; simp [coeff_one]
  rw [self_term,if_neg (fun u => eq (ext_val u))] at h
  simpa [eq] using h

def Desc (s : ℕ → Scale.{u}) := StrictAnti (fun n => (s n).val)
def sums (s : ℕ → Scale.{u}) : ℕ → Surreal.{u}
  | 0 => 0
  | n+1 => sums s n + (s n).val

theorem close_sum (h : Desc s) {m n : ℕ} (l : n ≤ m) :
    (s n).weak.mem (sums s m - sums s n) := by
  induction m,l using Nat.le_induction with
  | base => rw [_root_.sub_self];exact (s n).weak.zero
  | succ k hk ih =>
    rw [sums,add_sub_right_comm]
    exact (s n).weak.add ih (posDom (s k).pos.le (h.antitone hk))

theorem bracket (h : Desc s) (n m : ℕ) :
    sums s (n+1) < sums s (m+1)+(s m).val := by
  rcases le_total (n+1) (m+1) with l|l
  · have inc : StrictMono (sums s) := strictMono_nat_of_lt_succ
      (fun i => by rw [sums]; exact lt_add_of_pos_right _ (s i).pos)
    exact (inc.monotone l).trans_lt (lt_add_of_pos_right _ (s m).pos)
  have a := nest (h (Nat.lt_succ_self m)) _ (close_sum h l)
  by_contra! g
  exact a (posDom (s m).pos.le (by linarith))

theorem coeff_sums (h : Desc s) (n : ℕ) (f : Scale.{u}) :
    coeff (sums s n) f = if ∃ i < n, s i = f then 1 else 0 := by
  induction n with
  | zero =>
    simp only [sums,Nat.not_lt_zero,false_and,exists_false,if_false]
    exact f.coordinate.map_zero
  | succ n ih =>
    rw [sums,coeff_add,Pi.add_apply,ih,single]
    by_cases eq : s n = f
    · rw [if_pos eq,if_pos (show ∃ i < n+1,s i = f from ⟨n,Nat.lt_succ_self _,eq⟩),
        if_neg (by
          rintro ⟨i,l,t⟩
          exact (h l).ne (congrArg Scale.val (eq.trans t.symm))),zero_add]
    have u : (∃ i < n+1,s i = f) ↔ ∃ i < n,s i = f := by
      constructor
      · rintro ⟨i,l,t⟩
        exact ⟨i,(Nat.le_of_lt_succ l).lt_of_ne (fun w => eq (w ▸ t)),t⟩
      rintro ⟨i,l,t⟩
      exact ⟨i,by omega,t⟩
    simp only [if_neg eq,u,add_zero]

def Tail (x : Surreal.{u}) (s : ℕ → Scale.{u}) :=
  ∀ d, coeff x d = if ∃ n, s n = d then 1 else 0

theorem tail_exists (h : Desc s) : ∃ x, Tail x s := by
  obtain ⟨z,l,r⟩ := interpolate (fun n : ULift.{u} ℕ => sums s (n.down+1))
    (fun n : ULift.{u} ℕ => sums s (n.down+1)+(s n.down).val)
    (fun i j => bracket h i.down j.down)
  let T := {x : Surreal.{u} | ∀ d : Scale.{u}, (∃ n, (s n).val < d.val) →
    coeff x d = if ∃ n, s n = d then 1 else 0}
  have hz : z ∈ T := by
    rintro d ⟨i,g⟩
    have a := l ⟨i⟩
    have b := r ⟨i⟩
    have v : (s i).weak.mem (z-sums s (i+1)) :=
      posDom (sub_nonneg.mpr a.le) (by change z < sums s (i+1)+(s i).val at b;linarith)
    have q := coeff_tiny (nest g _ v)
    change d.coordinate _ = _ at q
    rw [map_sub,sub_eq_zero] at q
    have t : (∃ j < i+1,s j = d) ↔ ∃ j,s j = d := by
      constructor
      · rintro ⟨j,_,eq⟩;exact ⟨j,eq⟩
      rintro ⟨j,eq⟩
      exact ⟨j,by
        by_contra! u
        exact g.not_le ((congrArg Scale.val eq.symm).le.trans (h.antitone (by omega))),eq⟩
    exact q.trans ((coeff_sums h (i+1) d).trans (by simp only [t]))
  obtain ⟨x,hx,eq⟩ := csInf_mem (show (length '' T).Nonempty from ⟨_,z,hz,rfl⟩)
  refine ⟨x,fun d => ?_⟩
  by_cases u : ∃ n, (s n).val < d.val
  · exact hx d u
  have k : ∀ n, d.val < (s n).val := fun n =>
    (le_of_not_gt (fun a => u ⟨n+1,a⟩)).trans_lt (h (Nat.lt_succ_self n))
  rw [if_neg (by rintro ⟨n,rfl⟩;exact (k n).false)]
  by_contra ne
  have m : d.weak.trunc x ∈ T := by
    rintro f ⟨n,g⟩
    rw [weak_coeff,if_pos ((k n).trans g),hx _ ⟨n,g⟩]
  exact ((grows (d.nonzero_iff.mp ne)).trans_le (d.strict.shorter x)).not_le
    (eq.le.trans (csInf_le' (s := length '' T) ⟨_,m,rfl⟩))

theorem ranks (h : Desc s) (a : ∀ n, s n ∈ active x) (k : Ordinal.{u})
    (lo : k ≤ (supportScan x).before (s 0)) : k+omega0 ≤ nu x := by
  have v (n : ℕ) : k+n ≤ (supportScan x).before (s n) := by
    induction n with
    | zero => simpa using lo
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ]
      exact succ_le_of_lt (ih.trans_lt ((supportScan x).step _ _ (a _) (h (Nat.lt_succ_self n))))
  apply add_le_of_forall_add_lt omega0_pos
  intro i hi
  obtain ⟨n,rfl⟩ := lt_omega0.mp hi
  exact (v n).trans_lt ((supportScan x).inside _ (a n))

theorem omega_support (h : Desc s) (a : ∀ f, f ∈ active x ↔ ∃ n, s n = f) :
    nu x = omega0 := by
  have m (n : ℕ) := (a _).mpr ⟨n,rfl⟩
  have r (n : ℕ) : (supportScan x).before (s n) ≤ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra! l
      obtain ⟨f,hf,t⟩ := (supportScan x).full _ (l.trans ((supportScan x).inside _ (m n)))
      obtain ⟨j,rfl⟩ := (a _).mp hf
      have u : (s n).val < (s j).val := (supportScan x).ordered _ hf _ (m n) (t.trans_lt l)
      have lt : j < n := lt_of_not_ge fun v => u.not_le (h.antitone v)
      exact (show (j:Ordinal.{u}) < n by exact_mod_cast lt).not_le (t.ge.trans (ih j lt))
  apply le_antisymm
  · by_contra! l
    obtain ⟨f,hf,t⟩ := (supportScan x).full _ l
    obtain ⟨j,rfl⟩ := (a _).mp hf
    exact (nat_lt_omega0 j).not_le (t.ge.trans (r j))
  simpa using ranks h m 0 (Ordinal.zero_le _)

def prepend (e : Scale.{u}) (s : ℕ → Scale.{u}) : ℕ → Scale.{u}
  | 0 => e
  | n+1 => s n

theorem prepend_desc (h : Desc s) (l : (s 0).val < e.val) : Desc (prepend e s) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  cases i with
  | zero => exact l
  | succ n => exact h (Nat.lt_succ_self n)

theorem head_tail (h : Tail x s) (e f : Scale.{u}) :
    f ∈ active (e.val+x) ↔ ∃ n, prepend e s n = f := by
  rw [← Scale.nonzero_iff,coeff_add,Pi.add_apply,single,h]
  have t : (∃ n, prepend e s n = f) ↔ e = f ∨ ∃ n, s n = f := by
    constructor
    · rintro ⟨_|n,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨n,rfl⟩
    rintro (rfl|⟨n,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨n+1,rfl⟩
  rw [t]
  split_ifs <;> simp_all

theorem examples (e : Scale.{u}) (h : Desc s) (g : Desc t) (l : (s 0).val < e.val)
    (v : ∀ n, (t 0).val < (s n).val) :
    (∃ a b : Surreal.{u}, Disjoint (active a) (active b) ∧ nu (a+b) < nu a ♯ nu b) ∧
    (∃ a b : Surreal.{u}, (active a ∩ active b).Nonempty ∧ nu (a+b) = nu a ♯ nu b) := by
  obtain ⟨x,hx⟩ := tail_exists h
  obtain ⟨y,hy⟩ := tail_exists g
  have a := omega_support (prepend_desc h l) (head_tail hx e)
  have b := omega_support (prepend_desc g ((v 0).trans l)) (head_tail hy e)
  have he : e ∈ active e.val := e.nonzero_iff.mp (by rw [coeff_one];norm_num)
  constructor
  · refine ⟨e.val,x,Set.disjoint_left.mpr ?_,?_⟩
    · intro d u w
      rw [← Scale.nonzero_iff,single] at u
      split at u
      next eq =>
        subst d
        have z : ¬ ∃ n, s n = e := by
          rintro ⟨n,q⟩
          exact ((h.antitone (Nat.zero_le n)).trans_lt l).ne (congrArg Scale.val q)
        rw [← Scale.nonzero_iff,hx,if_neg z] at w
        exact w rfl
      exact u rfl
    have r : nu x = omega0 := omega_support h (fun f => by
      rw [← Scale.nonzero_iff,hx];simp)
    rw [a,r]
    exact lt_of_eq_of_lt (zero_nadd _).symm (nadd_lt_nadd_right
      ((Ordinal.zero_le _).trans_lt ((supportScan e.val).inside _ he)) _)
  let z := e.val+x+(e.val+y)
  have mem (d : Scale.{u}) (m : d = e ∨ (∃ n, s n = d) ∨ (∃ n, t n = d)) :
      d ∈ active z := by
    rw [← Scale.nonzero_iff]
    simp only [z,coeff_add,Pi.add_apply,single,hx d,hy d]
    rw [eq_comm (a := d)] at m
    split_ifs <;> norm_num
    all_goals tauto
  refine ⟨e.val+x,e.val+y,⟨e,(head_tail hx _ _).mpr ⟨0,rfl⟩,
    (head_tail hy _ _).mpr ⟨0,rfl⟩⟩,le_antisymm (nu_add _ _) ?_⟩
  rw [a,b,show omega0 ♯ omega0 = (omega0:Ordinal.{u})+omega0 from by
    apply le_antisymm
    · simpa [block,Ordinal.div_self omega0_ne_zero,one_nadd,← Ordinal.add_one_eq_succ,
        mul_add] using (Dissertation.B045.block_bound omega0_ne_zero
          (show Principal (· ♯ ·) (omega0:Ordinal.{u}) by simpa using
            (principal_natural (1:Ordinal.{u}))) omega0 omega0)
    · exact add_le_nadd _ _]
  apply ranks (x := z) g (fun n => mem _ (.inr (.inr ⟨n,rfl⟩)))
  have aux (n : ℕ) : (n:Ordinal.{u}) ≤ (supportScan z).before (s n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
      exact succ_le_of_lt (ih.trans_lt ((supportScan z).step _ _
        (mem _ (.inr (.inl ⟨n,rfl⟩))) (h (Nat.lt_succ_self n))))
  by_contra! lt
  obtain ⟨n,hn⟩ := lt_omega0.mp lt
  exact (aux n).not_lt (((supportScan z).step _ _ (mem _ (.inr (.inl ⟨n,rfl⟩))) (v n)).trans_eq hn)

theorem counterexamples :
    (∃ a b : Surreal.{u}, Disjoint (active a) (active b) ∧ nu (a+b) < nu a ♯ nu b) ∧
    (∃ a b : Surreal.{u}, (active a ∩ active b).Nonempty ∧ nu (a+b) = nu a ♯ nu b) := by
  obtain ⟨e,_⟩ := onto (0:Surreal.{u})
  choose chain hc using fun (d : Scale.{u}) (n : ℕ) => onto (power d - (n+1))
  have desc (d : Scale.{u}) : Desc (chain d) := by
    intro i j l
    apply power_lt.mp
    rw [hc,hc]
    exact sub_lt_sub_left (add_lt_add_right (by exact_mod_cast l : (i:Surreal.{u}) < j) 1) _
  have head (d : Scale.{u}) : (chain d 0).val < d.val := by
    rw [← power_lt,hc];simp
  obtain ⟨b,_,v⟩ := between_scales (fun i : PEmpty.{u+1} => PEmpty.elim i)
    (fun n : ULift.{u} ℕ => chain e n.down) (fun i => PEmpty.elim i)
  exact examples e (desc e) (desc b) (head e) (fun n => (head b).trans (v ⟨n⟩))
end Dissertation.B047
