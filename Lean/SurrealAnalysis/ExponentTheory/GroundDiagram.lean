import SurrealAnalysis.Exponential.GraphComparison

/-! B085. Closed terms, ordinal instances, and the precise role of the
upper bound in item (17). The ambient values are actual surreals. -/
noncomputable section
universe u
namespace Dissertation.GroundDiagram
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.B049
open Dissertation.SurdReview Dissertation.B060 Dissertation.LeaderGraph
open Dissertation.ExpDiagram Dissertation.GuardComparison Dissertation.GraphComparison
open scoped NaturalOps
local notation "ι" => Ordinal.toSurreal
local notation "W" => omegaMap
local notation "T" => eps 0

/-- Below the first epsilon number, taking an ordinal power of omega
strictly increases the exponent. -/
theorem below_first {a : Ordinal.{u}} (h : a < T) : a < omega0 ^ a := by
  by_contra! bad
  have hf : ∀ b, ∀ _ : b < (1 : Ordinal.{u}), phi b a ≤ a := by
    intro b hb
    rwa [lt_one_iff_zero.mp hb,B060.phi_zero]
  obtain ⟨c,hc⟩ := (le_iff_derivBFamily.{u,u} (o := 1)
    (f := fun i _ => phi i) (fun i _ => phi_normal i)).mp hf
  have eq : phi 1 c = a := by
    rw [phi_nonzero one_ne_zero]
    exact hc
  exact h.not_le (((phi_normal _).monotone (Ordinal.zero_le c)).trans_eq eq)

/-- Gonshor 5.4(c). Each smaller ordinal is a sum of powers belonging
to the strict Archimedean subgroup below W(a). Compare birthdays to
identify W(a) with the ordinal power, including at limits. -/
theorem ordinal_power (a : Ordinal.{u}) : W (ι a) = ι (omega0 ^ a) := by
  induction a using Ordinal.induction with
  | h a ih =>
    let e := (onto (ι a)).choose
    have small (b : Ordinal.{u}) (hb : b < omega0 ^ a) : e.strict.mem (ι b) := by
      induction b using Ordinal.induction with
      | h b prev =>
        rcases (Ordinal.zero_le b).eq_or_lt with rfl|p
        · rw [emb_zero]
          exact e.strict.zero
        obtain ⟨r,d,eq,agree⟩ := last_power b p
        rw [eq] at hb ⊢
        have l : d < a := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
          ((Ordinal.le_add_left _ _).trans_lt hb)
        rw [agree _ le_rfl,emb_add,← ih d l]
        apply e.strict.add
        · have lt : r < b := by rw [eq]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
          exact prev r lt ((Ordinal.le_add_right _ _).trans_lt hb)
        · exact scale_order (toSurreal.strictMono l)
    have low (b : Ordinal.{u}) (hb : b < omega0 ^ a) : ι b < W (ι a) := by
      by_contra! bad
      exact small b hb (posDom (positive _).le bad)
    have h : length (W (ι a)) = omega0 ^ a := by
      apply le_antisymm
      · simpa only [length_ordinal] using omega_upper (ι a)
      · exact le_of_not_gt fun bad => (low _ bad).not_le (le_length _)
    apply le_antisymm ((le_length _).trans_eq (congrArg ι h))
    by_contra! bad
    obtain ⟨x,l,_,k⟩ := Address.earlier_between bad (h.trans (length_ordinal _).symm)
    exact (low _ (k.trans_eq h)).not_le (l.le.trans (le_length _))

/-- Closed terms of precisely the displayed signature. No parameter
constructor and no symbol for a variable ordinal. -/
inductive Closed
  | zero | one
  | plus (l r : Closed) | neg (l : Closed) | times (l r : Closed)
  | exp (l : Closed) | omega (l : Closed)

structure Operations (A : Type*) where
  zero : A
  one : A
  plus : A → A → A
  neg : A → A
  times : A → A → A
  exp : A → A
  omega : A → A

def eval {A : Type*} (M : Operations A) : Closed → A
  | .zero => M.zero
  | .one => M.one
  | .plus l r => M.plus (eval M l) (eval M r)
  | .neg l => M.neg (eval M l)
  | .times l r => M.times (eval M l) (eval M r)
  | .exp l => M.exp (eval M l)
  | .omega l => M.omega (eval M l)

def ambient (E : Surreal.{u} → Surreal.{u}) : Operations Surreal.{u} :=
  ⟨0,1,(· + ·),Neg.neg,(· * ·),E,W⟩

/-- Closure at the first epsilon height for the two operations whose
closure the manuscript takes from van den Dries and Ehrlich. -/
abbrev Tree := {x : Surreal.{u} // length x < T}

structure Closure (E : Surreal.{u} → Surreal.{u}) : Prop where
  prod : ∀ x y : Tree.{u}, length (x.val * y.val) < T
  exp : ∀ x : Tree.{u}, length (E x.val) < T

variable {E g : Surreal.{u} → Surreal.{u}}

def induced (h : Closure E) : Operations Tree.{u} where
  zero := ⟨0,by rw [length_zero]; exact phi_pos zero_lt_one 0⟩
  one := ⟨1,by rw [← emb_unit,length_ordinal]; exact one_lt_phi zero_lt_one 0⟩
  plus x y := ⟨x.val+y.val,(length_add_le _ _).trans_lt
    (nadd_lt_omega_fixed (eps_omega_fixed 0) x.property y.property)⟩
  neg x := ⟨-x.val,by rw [length_neg]; exact x.property⟩
  times x y := ⟨x.val*y.val,h.prod x y⟩
  exp x := ⟨E x.val,h.exp x⟩
  omega x := ⟨W x.val,omega_closed (eps_omega_fixed 0) x.property⟩

theorem term_agreement (h : Closure E) (t : Closed) :
    (eval (induced h) t).val = eval (ambient E) t := by
  induction t <;> simp_all only [eval,induced,ambient]

theorem ground_agreement (h : Closure E) (l r : Closed) :
    let a := eval (induced h) l
    let b := eval (induced h) r
    let x := eval (ambient E) l
    let y := eval (ambient E) r
    (a = b ↔ x = y) ∧ (a < b ↔ x < y) ∧ (a ≠ b ↔ x ≠ y) ∧ (¬a < b ↔ ¬x < y) := by
  simp only [← term_agreement h]
  exact ⟨Subtype.ext_iff,Iff.rfl,not_congr Subtype.ext_iff,Iff.rfl⟩

/-- Names are uniform in the interpretation of exp. Peel the last
power from the Cantor sum at each step, so the two additions agree. -/
theorem names {a : Ordinal.{u}} (h : a < T) :
    ∃ t : Closed, ∀ E : Surreal.{u} → Surreal.{u}, eval (ambient E) t = ι a := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with rfl|p
    · exact ⟨.zero,fun _ => emb_zero.symm⟩
    obtain ⟨r,d,eq,agree⟩ := last_power a p
    have hr : r < a := by rw [eq]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have hd : d < a := by
      have le : omega0 ^ d ≤ a := by rw [eq]; exact Ordinal.le_add_left _ _
      exact ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
        (le.trans_lt (below_first h)))
    obtain ⟨l,hl⟩ := ih r hr (hr.trans h)
    obtain ⟨t,ht⟩ := ih d hd (hd.trans h)
    refine ⟨.plus l (.omega t),fun E => ?_⟩
    change eval (ambient E) l + W (eval (ambient E) t) = _
    rw [hl,ht,ordinal_power,eq,agree _ le_rfl,emb_add]

theorem signed_names (h : Closure E) {a : Ordinal.{u}} (ha : a < T) :
    ∃ t : Closed, (eval (induced h) t).val = ι a ∧
      (eval (induced h) (.neg t)).val = -ι a := by
  obtain ⟨t,ht⟩ := names ha
  refine ⟨t,term_agreement h t |>.trans (ht E),?_⟩
  rw [term_agreement]
  exact congrArg Neg.neg (ht E)

/-- Derive the required fragment of 10.14 directly from the ordinal
cuts of 10.11. No assumption that g fixes a particular interval. -/
theorem fixed_below (cuts : OrdinalCuts g) {a : Ordinal.{u}} (pa : 0 < a)
    (ha : a < T) : g (ι a) = ι a := by
  induction a using Ordinal.induction with
  | h a ih =>
    have p : 0 < ι a := emb_zero ▸ toSurreal.strictMono pa
    obtain ⟨c,lc,pr⟩ := cuts a p
    have low : c < ι a := by
      have m := (le_length (W c)).trans (toSurreal.monotone (leader_bound lc).2)
      rw [length_ordinal] at m
      apply increasing.lt_iff_lt.mp
      rw [ordinal_power]
      exact m.trans_lt (toSurreal.strictMono (below_first ha))
    have nn : 0 ≤ c := by
      by_contra! l
      have u : W 0 ≤ ι a := by
        rw [unit,← emb_unit]
        exact toSurreal.monotone (le_of_not_gt fun h => pa.ne' (lt_one_iff_zero.mp h))
      exact scale_order l ((posDom (positive _).le u).trans lc.1)
    apply unique_value pr
    refine ⟨⟨?_,fun _ k => False.elim k⟩,?_⟩
    · rintro z (hz|⟨b,pb,l,rfl⟩)
      · exact (Set.mem_singleton_iff.mp hz).trans_lt low
      have q : 0 < b := toSurreal.lt_iff_lt.mp (by rwa [emb_zero])
      rw [ih b l q (l.trans ha)]
      exact toSurreal.strictMono l
    · intro z hz
      rw [length_ordinal]
      by_contra! bad
      have pz : 0 < z := nn.trans_lt (hz.1 c (.inl rfl))
      have l := pz.trans_le (le_length z)
      have q : 0 < length z := toSurreal.lt_iff_lt.mp (by rwa [emb_zero])
      exact (hz.1 _ (.inr ⟨length z,l,bad,(ih _ bad q (bad.trans ha)).symm⟩)).not_le
        (le_length z)

/-- On the closed ordinal terms below epsilon zero the positive
identity holds precisely off zero. No negative instance survives. -/
theorem ordinal_instances (mono : StrictMono E) (fin : ∃ n : ℕ, E 1 < n)
    (rel : Relation E g) (cuts : OrdinalCuts g) {a : Ordinal.{u}} (ha : a < T) :
    (E (W (ι a)) = W (W (ι a)) ↔ 0 < a) ∧ E (W (-ι a)) < W (W (-ι a)) := by
  refine ⟨?_,Dissertation.ExpDiagram.nonpositive mono fin (neg_nonpos.mpr (B049.nonneg _))⟩
  rw [exact_domain mono fin rel]
  have q : 0 < ι a ↔ 0 < a := by
    simpa only [emb_zero] using (toSurreal.lt_iff_lt (a := 0) (b := a))
  exact ⟨fun h => q.mp h.1,fun p => ⟨q.mpr p,fixed_below cuts p ha⟩⟩

/-- The exponent epsilon zero minus one lies beyond all the ordinal
caps in item (17). Its leader yields a strict counterexample using
only the first Left bound of the g-recursion at this input. -/
theorem cap_obstruction (rel : Relation E g)
    (left : ∀ x y, 0 < x → Leader x y → y < g x) :
    let a := ι (eps (0 : Ordinal.{u}))
    let x := a - 1
    1 < x ∧ x < a ∧ (∀ b : Ordinal.{u}, b < T → ι b < x) ∧
      Leader x a ∧ W (W x) < E (W x) := by
  intro a x
  have caps (b : Ordinal.{u}) (h : b < T) : ι b < x := by
    apply lt_sub_iff_add_lt.mpr
    rw [← emb_succ]
    exact toSurreal.strictMono ((epsilon_limit (eps_omega_fixed 0)).succ_lt h)
  have p : 1 < x := by rw [← emb_unit]; exact caps 1 (one_lt_phi zero_lt_one _)
  have px := zero_lt_one.trans p
  have l : x < a := sub_lt_self _ zero_lt_one
  have lead : Leader x a := by
    have w : W a = a := by unfold a; rw [ordinal_power,eps_omega_fixed]
    rw [Leader,w]
    refine ⟨posDom px.le l.le,⟨2,?_⟩⟩
    rw [abs_of_pos (px.trans l),abs_of_pos px,Nat.cast_ofNat,two_mul]
    exact (show a = x+1 from (sub_add_cancel a 1).symm).trans_le
      (add_le_add le_rfl p.le)
  refine ⟨p,l,caps,lead,?_⟩
  rw [rel x px]
  exact increasing (increasing (l.trans (left x a px lead)))

/-- The positive-input canonical cut of Theorem 10.11. The zero
predecessor cannot supply a recursive call. -/
def PositiveCuts (g : Surreal.{u} → Surreal.{u}) :=
  ∀ x, 0 < x → ∃ c, Leader x c ∧ Presents
    ⟨{c} ∪ {z | ∃ l ∈ (canonical x).L, 0 < l ∧ z = g l},
     {z | ∃ r ∈ (canonical x).R, z = g r}⟩ (g x)

theorem index_lt_input {x c : Surreal.{u}} (hx : 0 < x) (lc : Leader x c)
    {a : Ordinal.{u}} (ha : a < T) (cap : x ≤ ι a) : c < x := by
  by_contra! high
  let e := (onto c).choose
  have low (b : Ordinal.{u}) (hb : b < T) : e.strict.mem (ι b) ∧ ι b < x := by
    induction b using Ordinal.induction with
    | h b ih =>
      rcases (Ordinal.zero_le b).eq_or_lt with rfl|p
      · rw [emb_zero]; exact ⟨e.strict.zero,hx⟩
      obtain ⟨r,d,eq,agree⟩ := last_power b p
      have hr : r < b := by rw [eq]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      have hd : d < b := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
        ((show omega0 ^ d ≤ b by rw [eq]; exact Ordinal.le_add_left _ _).trans_lt
          (below_first hb))
      have small : e.strict.mem (ι b) := by
        rw [eq,agree _ le_rfl,emb_add,← ordinal_power]
        apply e.strict.add
        · exact (ih r hr (hr.trans hb)).1
        · exact scale_order ((ih d hd (hd.trans hb)).2.trans_le high)
      exact ⟨small,lt_of_not_ge fun h => small (lc.2.trans (posDom hx.le h))⟩
  exact (low a ha).2.not_le cap

/-- Item (17), including nonordinal inputs. Predecessors within the
interval are handled by birthday induction. Monotonicity and the two
fixed endpoints control any predecessors lying outside it. -/
theorem capped_interval (mono : StrictMono E) (rel : Relation E g)
    (oc : OrdinalCuts g) (pc : PositiveCuts g)
    {a : Ordinal.{u}} (ha : a < T) {x : Surreal.{u}} (l : 1 ≤ x) (r : x ≤ ι a) :
    g x = x ∧ E (W x) = W (W x) := by
  have rise {s t : Surreal.{u}} (p : 0 < s) (h : s < t) : g s < g t := by
    have z := mono (increasing h)
    rw [rel s p,rel t (p.trans h)] at z
    exact increasing.lt_iff_lt.mp (increasing.lt_iff_lt.mp z)
  have one : g 1 = 1 := by
    rw [← emb_unit]
    exact fixed_below oc zero_lt_one (one_lt_phi zero_lt_one _)
  have ap := (zero_lt_one.trans_le l).trans_le r
  have last : g (ι a) = ι a :=
    fixed_below oc (toSurreal.lt_iff_lt.mp (by rwa [emb_zero])) ha
  have fix (b : Ordinal.{u}) (t : Surreal.{u}) (len : length t = b)
      (lt : 1 ≤ t) (rt : t ≤ ι a) : g t = t := by
    induction b using Ordinal.induction generalizing t with
    | h b ih =>
      have pt := zero_lt_one.trans_le lt
      obtain ⟨c,lc,pr⟩ := pc t pt
      have gl : 1 ≤ g t := by
        rcases lt.eq_or_lt with eq|h
        · rw [← eq,one]
        exact one.symm.trans_le (rise zero_lt_one h).le
      have gr : g t ≤ ι a := by
        rcases rt.eq_or_lt with eq|h
        · rw [eq,last]
        exact (rise pt h).trans_le last.le |>.le
      have z : Between (canonical t) (g t) := by
        constructor
        · intro y hy
          rcases lt_or_ge y 1 with u|u
          · exact u.trans_le gl
          have e := ih _ ((prior_shorter hy.1).trans_eq len) y rfl u (hy.2.le.trans rt)
          exact pr.1.1 y (.inr ⟨y,hy,zero_lt_one.trans_le u,e.symm⟩)
        · intro y hy
          rcases lt_or_ge (ι a) y with u|u
          · exact gr.trans_lt u
          have e := ih _ ((prior_shorter hy.1).trans_eq len) y rfl (lt.trans hy.2.le) u
          exact pr.1.2 y ⟨y,hy,e.symm⟩
      apply unique_value (A := canonical t) _ (canonical_presents t)
      refine ⟨z,fun y hy => le_trans (pr.2 t ?_) ((canonical_presents t).2 y hy)⟩
      constructor
      · rintro z (hz|⟨y,hy,py,rfl⟩)
        · exact (Set.mem_singleton_iff.mp hz).trans_lt (index_lt_input pt lc ha rt)
        rcases lt_or_ge y 1 with u|u
        · exact (rise py u).trans_le (one.le.trans lt)
        rw [ih _ ((prior_shorter hy.1).trans_eq len) y rfl u (hy.2.le.trans rt)]
        exact hy.2
      · rintro _ ⟨y,hy,rfl⟩
        rcases lt_or_ge (ι a) y with u|u
        · exact (rt.trans last.ge).trans_lt (rise ap u)
        rw [ih _ ((prior_shorter hy.1).trans_eq len) y rfl (lt.trans hy.2.le) u]
        exact hy.2
  have eq := fix _ x rfl l r
  exact ⟨eq,by rw [rel x (zero_lt_one.trans_le l),eq]⟩

/-- Every negative exponent begins with a minus. Simplicity of W then
rules out a shorter positive number with a negative leading exponent. -/
theorem first_small {y c : Surreal.{u}} (h : Leader y c)
    (l : length y < length (W (-1))) : 0 ≤ c := by
  by_contra! hc
  let e := (onto (-1 : Surreal.{u})).choose
  let f := (onto c).choose
  have pe : power e = -1 := (onto _).choose_spec
  have pf : power f = c := (onto _).choose_spec
  have branch (i : Ordinal.{u}) (hi : i < e.exponent.len) (d : Scale.{u})
      (b : d.exponent.branch e.exponent i) : power d = 0 := by
    have k : length (power d) < length (power e) := by
      rw [(power_matches d).1,b.1,(power_matches e).1]
      exact hi
    rw [pe,length_neg,← emb_unit,length_ordinal] at k
    have z := lt_one_iff_zero.mp k
    have lo := le_length (-(power d))
    have up := le_length (power d)
    rw [length_neg,z,emb_zero,neg_nonpos] at lo
    rw [z,emb_zero] at up
    exact le_antisymm up lo
  refine l.not_le ((scale_simple e f ?_ ?_).trans (leader_bound h).2)
  · intro i hi d b s
    have u := power_lt.mpr (Scale.exponent_compare.mp (Scale.branch_lt b s))
    rw [branch i hi d b,pe] at u
    exact (u.not_le (neg_nonpos.mpr zero_le_one)).elim
  · intro i hi d b _
    apply power_lt.mp
    rwa [pf,branch i hi d b]

theorem leader_unique {x y z : Surreal.{u}} (h : Leader x y) (k : Leader x z) : y = z :=
  le_antisymm (le_of_not_gt fun u => scale_order u (h.2.trans k.1))
    (le_of_not_gt fun u => scale_order u (k.2.trans h.1))

theorem left_bound (pc : PositiveCuts g) {x c : Surreal.{u}}
    (p : 0 < x) (l : Leader x c) : c < g x := by
  obtain ⟨b,h,pr⟩ := pc x p
  rw [leader_unique l h]
  exact pr.1.1 b (.inl rfl)

theorem reciprocal_index (pc : PositiveCuts g) : g (W (-1)) = 0 := by
  obtain ⟨c,h,pr⟩ := pc (W (-1)) (positive _)
  have q : c = -1 := leader_unique h ⟨Dom.refl _,Dom.refl _⟩
  apply unique_value pr
  refine ⟨⟨?_,?_⟩,fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩
  · rintro z (hz|⟨l,hl,pl,rfl⟩)
    · exact ((Set.mem_singleton_iff.mp hz).trans q).trans_lt (neg_lt_zero.mpr zero_lt_one)
    obtain ⟨b,k⟩ := leader_exists pl.ne'
    have u := first_small k (prior_shorter hl.1)
    exact (scale_order ((neg_lt_zero.mpr zero_lt_one).trans_le u)
      (k.2.trans (posDom pl.le hl.2.le))).elim
  · rintro z ⟨r,hr,rfl⟩
    have p := (positive _).trans hr.2
    obtain ⟨b,k⟩ := leader_exists p.ne'
    exact (first_small k (prior_shorter hr.1)).trans_lt (left_bound pc p k)

theorem both_values (oc : OrdinalCuts g) (pc : PositiveCuts g) (rel : Relation E g) :
    E (W 1) = W (W 1) ∧ E (W (W (-1))) = W 1 := by
  apply specials rel _ (reciprocal_index pc)
  rw [← emb_unit]
  exact fixed_below oc zero_lt_one (one_lt_phi zero_lt_one _)

end Dissertation.GroundDiagram
