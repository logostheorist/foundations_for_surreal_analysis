import SurrealAnalysis.Surds.SurdReview
import SurrealAnalysis.Pairs.ExponentValue

/-! B051. The omega map is the simplest positive representative with the
given exponent, using B047's exponent on the actual surreal quotient. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal SetTheory Dissertation.B045 Address Dissertation.B047
open Dissertation.B060 (length length_neg length_zero length_add_le length_eq_numericBirthday
  rho rho_le_length leading)
open scoped NaturalOps
variable {d : Scale.{u}} {a : Ordinal.{u}}

/-- The small family of left options of a least-birthday representative
controls every point below the number which is above the entire family. -/
theorem left_family (x : Surreal.{u}) :
    ∃ (I : Type u) (l : I → Surreal.{u}), (∀ i, l i < x ∧ length (l i) < length x) ∧
      ∀ t, t ≤ x → (∀ i, l i < t) → (word x).Prefix (word t) := by
  obtain ⟨⟨p,hp⟩,rfl,ep⟩ := length_eq_numericBirthday x
  refine ⟨p.LeftMoves,fun i => Surreal.mk _ (hp.moveLeft i),
    fun i => ⟨Surreal.mk_moveLeft_lt_mk hp i,earlierLeft hp i ep⟩,?_⟩
  intro t le h
  obtain ⟨z,lo,hi,m⟩ := separator le
  rcases hi.eq_or_lt with rfl|lt
  · exact min_prefix (.inr ⟨lo,le_rfl,m⟩)
  obtain ⟨⟨r,hr⟩,rfl,er⟩ := length_eq_numericBirthday z
  change r < p at lt
  rcases (PGame.lt_iff_exists_le hr hp).mp lt with ⟨i,hi⟩|⟨j,hj⟩
  · exact ((h i).not_le (lo.trans (Surreal.mk_le_mk.mpr hi))).elim
  · have n : length (Surreal.mk _ (hr.moveRight j)) < length (Surreal.mk r hr) := by
      exact earlierRight hr j er
    exact (n.not_le (m _ (lo.trans (Surreal.mk_lt_mk_moveRight hr j).le) hj)).elim

theorem part_bound_step (d : Scale.{u}) (n : ℕ) :
    length (d.part (n+1)) ≤ Order.succ (length (d.part n) ♯ length d.val) := by
  obtain ⟨I,l,hl,pref⟩ := left_family d.val
  let L : Option I → Surreal.{u} := fun i => i.elim 0 l
  let R := fun i => d.part n - L i
  have h (i) : L i < d.part (n+1) := by
    cases i with
    | none => exact d.part_pos _
    | some i =>
      change l i < _
      rcases le_or_gt (l i) 0 with v|v
      · exact v.trans_lt (d.part_pos _)
      have s : d.strict.mem (l i) := fun c =>
        (hl i).2.not_le (d.first _ v (posDom v.le (hl i).1.le) c)
      exact (le_abs_self _).trans_lt (Scale.tiny_part s _)
  have hlen (i) : length (L i) ≤ length d.val := by
    cases i with
    | none => change length 0 ≤ _; rw [length_zero]; exact Ordinal.zero_le _
    | some i => exact (hl i).2.le
  have u := d.double_part n
  refine birth_of_simplest L R _ (fun i j => ?_) ?_ _
    (fun i => Order.lt_succ_of_le ((hlen i).trans le_nadd_self)) ?_
  · unfold R
    linarith only [u,h i,h j]
  · intro t lo hi
    let b := min t (d.part n-t)
    have lb (i) : L i < b := lt_min (lo i) (by have v := hi i; unfold R at v; linarith)
    have pos : 0 < b := lb none
    have v : b ≤ t := min_le_left _ _
    have w : b ≤ d.part n-t := min_le_right _ _
    have le : b ≤ d.part (n+1) := by linarith
    have sm : Minimal b (d.part (n+1)+d.part (n+1)-b) (d.part (n+1)) := by
      by_cases c : Dom d.val b
      · exact Scale.trimmed pos c le
      have bd : b ≤ d.val := le.trans (by
        have aux (m : ℕ) : d.part m ≤ d.val := by
          induction m with
          | zero => rw [Scale.part_zero]
          | succ m ih => linarith only [ih,d.double_part m,d.part_pos (m+1)]
        exact aux _)
      exact Scale.part_interval (pref _ bd (fun i => lb (some i))) pos c _
    exact sm.2.2 t v (by linarith)
  · intro i
    apply Order.lt_succ_of_le
    unfold R
    rw [sub_eq_add_neg]
    exact (length_add_le _ _).trans (nadd_le_nadd_left (by rw [length_neg]; exact hlen i) _)

theorem part_small (l : length d.val < omega0 ^ a) (n : ℕ) :
    length (d.part n) < omega0 ^ a := by
  have h : a ≠ 0 := by
    intro hz
    rw [hz,opow_zero] at l
    have q := Dissertation.B060.le_length d.val
    rw [lt_one_iff_zero.mp l,B049.emb_zero] at q
    exact d.pos.not_le q
  induction n with
  | zero => rwa [Scale.part_zero]
  | succ n ih =>
    exact (part_bound_step _ _).trans_lt
      ((isLimit_opow_left isLimit_omega0 h).succ_lt (principal_natural a ih l))

theorem multiple_small (l : length d.val < omega0 ^ a) (n : ℕ) :
    length (n*d.val) < omega0 ^ a := by
  induction n with
  | zero => simpa using (opow_pos a omega0_pos)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (length_add_le _ _).trans_lt (principal_natural _ ih l)

/-- Any scale lying on the required side of every proper branch has the
entire exponent as a prefix. Its birthday is therefore no earlier. -/
theorem scale_simple (e f : Scale.{u})
    (lo : ∀ i < e.exponent.len, ∀ d : Scale.{u}, d.exponent.branch e.exponent i →
      e.exponent.sym i = 2 → d.val < f.val)
    (hi : ∀ i < e.exponent.len, ∀ d : Scale.{u}, d.exponent.branch e.exponent i →
      e.exponent.sym i = 0 → f.val < d.val) : length e.val ≤ length f.val := by
  have same (i : Ordinal.{u}) (h : i < e.exponent.len) :
      f.exponent.sym i = e.exponent.sym i := by
    induction i using Ordinal.induction with
    | h i ih =>
      obtain ⟨d,b,_⟩ := e.has_branch h
      have m : d.exponent.branch f.exponent i :=
        ⟨b.1,fun k hk => (b.2 k hk).trans (ih k hk (hk.trans h)).symm⟩
      rcases Word.colors _ _ h with s|s
      · exact (Word.lt_branch m (Scale.exponent_lt (hi i h d b s))).trans s.symm
      · exact (Scale.branch_plus m (Scale.exponent_lt (lo i h d b s))).trans s.symm
  have le : e.exponent.len ≤ f.exponent.len := by
    by_contra! bad
    exact Word.sign_ne_end bad ((same _ bad).symm.trans (Word.end_at rfl))
  have br : e.exponent.branch f.exponent e.exponent.len :=
    ⟨rfl,fun i h => (same i h).symm⟩
  rcases le.eq_or_lt with eq|lt
  · have h := Scale.branch_unique br (show f.exponent.branch f.exponent e.exponent.len
      from ⟨eq.symm,fun _ _ => rfl⟩)
    rw [h]
  · obtain ⟨d,b,u⟩ := f.has_branch lt
    exact (Scale.branch_unique br b).symm ▸ u.le

theorem scale_upper (e : Scale.{u}) : length e.val ≤ omega0 ^ e.exponent.len := by
  generalize hv : e.exponent.len = v
  induction v using Ordinal.induction generalizing e with
  | h v ih =>
    let r := typein (α := v.toType) (· < ·)
    have hr (i : v.toType) : r i < v := typein_lt_self i
    choose f hf _ using fun i : v.toType => e.has_branch ((hr i).trans_eq hv.symm)
    have sm (i) : length (f i).val < omega0 ^ v :=
      (ih _ (hr i) _ (hf i).1).trans_lt ((isNormal_opow one_lt_omega0).strictMono (hr i))
    let I := {i : v.toType // e.exponent.sym (r i) = 2}
    let J := {i : v.toType // e.exponent.sym (r i) = 0}
    let L : Option (I × ℕ) → Surreal.{u}
      | none => 0
      | some (i,n) => n*(f i.val).val
    let R : J × ℕ → Surreal.{u} := fun j => (f j.1.val).part j.2
    have l (i : I) : (f i.val).val < e.val :=
      Scale.exponent_compare.mp (Scale.branch_lt (hf _) i.property)
    have u (j : J) : e.val < (f j.val).val :=
      Scale.exponent_compare.mp (Word.minus_lt (hf _) j.property)
    apply birth_of_simplest L R
    · rintro (_|⟨i,n⟩) ⟨j,m⟩
      · exact (f j.val).part_pos m
      have h := (f i.val).grid_weak 0 n
      simp only [Int.cast_natCast,Scale.part_zero] at h
      exact (le_abs_self _).trans_lt (Scale.tiny_part (Scale.nest ((l i).trans (u j)) _ h) m)
    · intro t a b
      have pt : 0 < t := a none
      obtain ⟨g,c,m⟩ := Scale.exists_scale pt.ne'
      refine le_trans (scale_simple e g ?_ ?_) (g.first t pt c m)
      · intro k hk d hd s
        obtain ⟨i,rfl⟩ := typein_surj (α := v.toType) (· < ·)
          (show k < type (α := v.toType) (· < ·) by rw [type_toType,← hv]; exact hk)
        rw [Scale.branch_unique hd (hf i)]
        by_contra! bad
        obtain ⟨n,w⟩ := c.trans (posDom g.pos.le bad)
        rw [abs_of_pos pt,abs_of_pos (f i).pos] at w
        exact (a (some (⟨i,s⟩,n))).not_le w
      · intro k hk d hd s
        obtain ⟨i,rfl⟩ := typein_surj (α := v.toType) (· < ·)
          (show k < type (α := v.toType) (· < ·) by rw [type_toType,← hv]; exact hk)
        rw [Scale.branch_unique hd (hf i)]
        have small : (f i).strict.mem t :=
          Scale.confined fun n => by rw [abs_of_pos pt]; exact b (⟨i,s⟩,n)
        exact lt_of_not_ge (fun bad => small ((posDom (f i).pos.le bad).trans m))
    · rintro (_|⟨i,n⟩)
      · change length 0 < _
        rw [length_zero]
        exact opow_pos _ omega0_pos
      · exact multiple_small (sm i.val) n
    · exact fun j => part_small (sm j.1.val) j.2

def omegaMap (x : Surreal.{u}) := (onto x).choose.val

theorem omega_upper (x : Surreal.{u}) : length (omegaMap x) ≤ omega0 ^ length x := by
  let e := (onto x).choose
  have h : power e = x := (onto x).choose_spec
  have eq : length x = e.exponent.len := (congrArg length h.symm).trans (power_matches e).1
  rw [eq]
  exact scale_upper e

theorem corollary_nine {a b c : Surreal.{u}} (hb : rho b < rho a) (hc : rho c < rho a) :
    rho (omegaMap (b+c)) < omega0 ^ rho a ∧ omega0 ^ rho a ≤ omega0 ^ length a := by
  refine ⟨?_,(isNormal_opow one_lt_omega0).monotone (rho_le_length _)⟩
  have h : length a ≠ 0 := by
    intro l
    simp only [rho,leading,if_pos l] at hb
    exact hb.not_le (Ordinal.zero_le _)
  have e : rho a = omega0 ^ log omega0 (length a) := if_neg h
  rw [e] at hb hc ⊢
  exact omega_step omegaMap omega_upper hb hc

theorem omega_lower (x : Surreal.{u}) : length x ≤ length (omegaMap x) := by
  let e := (onto x).choose
  have h : power e = x := (onto x).choose_spec
  have eq : length x = e.exponent.len := (congrArg length h.symm).trans (power_matches e).1
  rw [eq]
  let w := word e.val
  exact csInf_le' (s := {j | w.len ≤ w.atPos e.atScale j})
    (le_enumOrd_self (w.unbounded e.atScale))

theorem scale_value (d : Scale.{u}) : omegaMap (power d) = d.val := by
  let e := (onto (power d)).choose
  have h : power e = power d := (onto (power d)).choose_spec
  exact le_antisymm (power_le.mp h.le) (power_le.mp h.ge)

theorem base_one {e : Ordinal.{u}} (h : 1 < e) :
    ¬ (∀ x < e, x ^ e = e) :=
  fun p => h.ne ((one_opow e).symm.trans (p 1 h))

theorem leading_zero (x : Ordinal.{u}) : leading x = 0 ↔ x = 0 := by
  by_cases h : x = 0
  · simp [leading,h]
  · rw [leading,if_neg h]
    exact iff_of_false (opow_pos _ omega0_pos).ne' h

theorem no_commute : leading (omega0 ^ (2:Ordinal.{u})) ≠ omega0 ^ leading (2:Ordinal.{u}) := by
  rw [leading_power]
  apply (isNormal_opow one_lt_omega0).strictMono.injective.ne
  have h : (2:Ordinal.{u}) < omega0 := nat_lt_omega0 2
  rw [leading,if_neg (by exact_mod_cast (by decide : (2:ℕ) ≠ 0)),log_eq_zero h,opow_zero]
  exact_mod_cast (by decide : (2:ℕ) ≠ 1)

/-- The sole external input here is subring closure at this cutoff
(van den Dries and Ehrlich, Corollary 4.4), including omega. -/
theorem product_exclusion {a b c : Surreal.{u}} {k : Ordinal.{u}}
    (h : rho a = omega0 ^ k)
    (closed : ∀ x y : Surreal.{u}, length x < rho a → length y < rho a → length (x*y) < rho a)
    (hb : rho b < rho a) (hc : rho c < rho a) : b*c ≠ a := by
  rw [h] at hb hc closed
  intro eq
  have l := closed b c (below_power.mp hb) (below_power.mp hc)
  rw [eq,← h] at l
  exact l.not_le (rho_le_length _)

end Dissertation.SurdReview
