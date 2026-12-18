import Mathlib.SetTheory.Surreal.Basic
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.NaturalOps

/-! B045. Ordinary ordinal addition is +, Hessenberg addition is ♯.
The ordinary product below is left multiplication by omega. -/
noncomputable section
universe u v
namespace Dissertation.B045
open Ordinal Order
open scoped NaturalOps
local notation "O" => Ordinal
local notation "W" => omega0

def infPart (a : O) := W * (a / W)

theorem split (a : O) : ∃ n : ℕ, infPart a + n = a := by
  obtain ⟨n,hn⟩ := lt_omega0.mp (mod_lt a omega0_ne_zero)
  exact ⟨n, by rw [← hn]; exact div_add_mod a W⟩

theorem inf_le (a : O) : infPart a ≤ a := mul_div_le _ _
theorem inf_mono : Monotone infPart.{u} := by
  intro a b h
  exact mul_le_mul_left' (div_le_left h W) _

theorem cut (a b : O) : infPart a ≤ infPart b ↔ a < b + W := by
  have h : b + W = infPart b + W := by
    obtain ⟨n,hn⟩ := split b
    conv => lhs; rw [← hn, add_assoc, principal_add_iff_add_left_eq_self.mp
      principal_add_omega0 _ (nat_lt_omega0 n)]
  rw [h]
  unfold infPart
  rw [← mul_succ, ← div_le omega0_ne_zero, Ordinal.mul_le_mul_iff_left omega0_pos]

theorem inf_add_nat (a : O) (n : ℕ) : infPart (a + n) = infPart a := by
  exact le_antisymm ((cut _ _).2 (add_lt_add_left (nat_lt_omega0 n) _))
    (inf_mono (le_add_right _ _))

theorem noLast (a : O) : infPart a = 0 ∨ IsLimit (infPart a) := by
  by_cases h : infPart a = 0
  · exact Or.inl h
  exact Or.inr (isLimit_iff_omega0_dvd.mpr ⟨h, a / W, rfl⟩)

theorem sum_closed {a b : O} (ha : a = 0 ∨ IsLimit a) (hb : b = 0 ∨ IsLimit b) :
    infPart (a ♯ b) = a ♯ b := by
  have nh : ∀ x < a ♯ b, succ x < a ♯ b := by
    intro x hx
    rcases lt_nadd_iff.mp hx with ⟨y,hy,h⟩ | ⟨y,hy,h⟩
    · rcases ha with rfl | hlim
      · exact ((Ordinal.zero_le _).not_lt hy).elim
      exact (succ_le_succ h).trans_lt (by rw [← succ_nadd]; exact nadd_lt_nadd_right (hlim.succ_lt hy) _)
    · rcases hb with rfl | hlim
      · exact ((Ordinal.zero_le _).not_lt hy).elim
      exact (succ_le_succ h).trans_lt (by rw [← nadd_succ]; exact nadd_lt_nadd_left (hlim.succ_lt hy) _)
  by_cases h : a ♯ b = 0
  · rw [h]; simp [infPart]
  exact div_mul_cancel omega0_ne_zero (isLimit_iff_omega0_dvd.mp ⟨h,nh⟩).2

theorem inf_nadd (a b : O) : infPart (a ♯ b) = infPart a ♯ infPart b := by
  obtain ⟨n,hn⟩ := split a
  obtain ⟨m,hm⟩ := split b
  calc
    _ = infPart ((infPart a + n) ♯ (infPart b + m)) := by rw [hn,hm]
    _ = _ := by
      rw [← nadd_nat, ← nadd_nat, ← nadd_assoc, nadd_right_comm (infPart a) n,
        nadd_nat, nadd_nat, inf_add_nat, inf_add_nat, sum_closed (noLast _) (noLast _)]

theorem equivalent (a b c : O) :
    infPart c ≤ infPart a ♯ infPart b ↔ c < a ♯ b + W := by
  rw [← inf_nadd, cut]

/- Split at an arbitrary principal scale. The expression on the right
is strictly increasing in each argument and so bounds the natural sum. -/
def block (k x y : O) := k * ((x / k) ♯ (y / k)) + (x % k ♯ (y % k))

theorem block_left {k : O} (hk : k ≠ 0) (hc : Principal (· ♯ ·) k)
    {x z : O} (h : x < z) (y : O) : block k x y < block k z y := by
  unfold block
  rcases (div_le_left h.le k).eq_or_lt with he | hl
  · have hr : x % k < z % k := by
      apply (add_lt_add_iff_left (k * (x / k))).mp
      rw [div_add_mod, he, div_add_mod]
      exact h
    rw [he]
    exact add_lt_add_left (nadd_lt_nadd_right hr _) _
  · refine (add_lt_add_left (hc (mod_lt x hk) (mod_lt y hk)) _).trans_le ?_
    rw [← mul_succ]
    exact (mul_le_mul_left' (succ_le_of_lt (nadd_lt_nadd_right hl _)) _).trans (le_add_right _ _)

theorem block_bound {k : O} (hk : k ≠ 0) (hc : Principal (· ♯ ·) k)
    (x y : O) : x ♯ y ≤ block k x y := by
  induction x using Ordinal.induction generalizing y with
  | h x ih =>
    induction y using Ordinal.induction with
    | h y jh =>
      refine nadd_le_iff.mpr ⟨fun z hz => (ih z hz y).trans_lt (block_left hk hc hz y), ?_⟩
      intro z hz
      apply (jh z hz).trans_lt
      have e : ∀ a b, block k a b = block k b a := by
        intro a b
        unfold block
        rw [nadd_comm (a / k), nadd_comm (a % k)]
      rw [e x z, e x y]
      exact block_left hk hc hz x

theorem principal_natural (d : O) : Principal (· ♯ ·) (W ^ d) := by
  induction d using Ordinal.induction with
  | h d ih =>
    intro a b ha hb
    by_cases h : d = 0
    · rw [h, opow_zero] at ha hb ⊢
      simp [lt_one_iff_zero.mp ha, lt_one_iff_zero.mp hb]
    let r := max (log W a) (log W b)
    have hr : r < d := max_lt (lt_log_of_lt_opow h ha) (lt_log_of_lt_opow h hb)
    let k := W ^ r
    have hk : k ≠ 0 := (opow_pos _ omega0_pos).ne'
    have hq : ∀ x : O, log W x ≤ r → x / k < W := by
      intro x hx
      rw [div_lt hk, ← opow_succ]
      exact lt_opow_of_log_lt one_lt_omega0 (lt_succ_of_le hx)
    have ht := principal_add_omega0
    have hn := hq a (le_max_left _ _)
    have hm := hq b (le_max_right _ _)
    have hnm : (a / k) ♯ (b / k) < W := by
      obtain ⟨n,en⟩ := lt_omega0.mp hm
      rw [en, nadd_nat]
      exact ht hn (nat_lt_omega0 n)
    apply (block_bound hk (ih r hr) a b).trans_lt
    unfold block
    apply (add_lt_add_left (ih r hr (mod_lt a hk) (mod_lt b hk)) _).trans_le
    rw [← mul_succ]
    refine (mul_le_mul_left' (succ_le_of_lt hnm) k).trans ?_
    unfold k
    rw [← opow_succ]
    exact opow_le_opow_right omega0_pos (succ_le_of_lt hr)

def separated (a b : O) : Prop :=
  ∀ p ∈ CNF W a, ∀ q ∈ CNF W b, 0 < p.1 → 0 < q.1 → q.1 ≤ p.1

theorem dvd_add {k a b : O} (ha : k ∣ a) (hb : k ∣ b) : k ∣ a+b := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m+n, (mul_add _ _ _).symm⟩

theorem divisible_head (a d : O)
    (h : ∀ p ∈ CNF W a, 0 < p.1 → d ≤ p.1) : W ^ d ∣ infPart a := by
  induction a using CNFRec W with
  | H0 => simp [infPart]
  | H a ha ih =>
    rw [CNF_ne_zero ha] at h
    by_cases hz : log W a = 0
    · have ht : a < W := by
        simpa only [opow_one] using lt_opow_of_log_lt one_lt_omega0
          (show log W a < 1 by rw [hz]; exact zero_lt_one)
      simp [infPart, div_eq_zero_of_lt ht]
    have hd := h _ (List.mem_cons_self _ _) (Ordinal.pos_iff_ne_zero.mpr hz)
    have dvd : ∀ i : O, i ≤ log W a → W ^ i ∣ W ^ log W a := by
      intro i hi
      exact ⟨W ^ (log W a - i), by rw [← opow_add, Ordinal.add_sub_cancel_of_le hi]⟩
    let m := W ^ log W a * (a / W ^ log W a)
    have dm : W ^ d ∣ m := dvd_mul_of_dvd_left (dvd d hd) _
    have wm : W ∣ m := by
      have hw := dvd 1 (one_le_iff_pos.mpr (Ordinal.pos_iff_ne_zero.mpr hz))
      rw [opow_one] at hw
      exact dvd_mul_of_dvd_left hw _
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    obtain ⟨n,hn⟩ := split (a % W ^ log W a)
    have he : a = m + infPart (a % W ^ log W a) + n := by
      rw [add_assoc,hn]
      exact (div_add_mod _ _).symm
    conv => rhs; rw [he, inf_add_nat]
    have hdvd : W ∣ m + infPart (a % W ^ log W a) :=
      dvd_add wm ⟨_,rfl⟩
    unfold infPart at hdvd ⊢
    rw [div_mul_cancel omega0_ne_zero hdvd]
    exact dvd_add dm ht

theorem separated_bound {a b c : O} (hs : separated a b)
    (h : infPart c ≤ infPart a ♯ infPart b) : c < a + b + W := by
  apply (cut _ _).mp
  by_cases hb : b = 0
  · simpa [hb,infPart] using h
  let d := log W b
  let k := W ^ d
  have hd : k ∣ infPart a := by
    apply divisible_head
    intro p hp hpos
    by_cases hz : d = 0
    · rw [hz]; exact Ordinal.zero_le _
    exact hs p hp (d, b / k) (by rw [CNF_ne_zero hb]; exact List.mem_cons_self _ _) hpos
      (Ordinal.pos_iff_ne_zero.mpr hz)
  have hk : k ≠ 0 := (opow_pos _ omega0_pos).ne'
  have he : infPart a ♯ b ≤ infPart a + b := by
    apply (block_bound hk (principal_natural d) _ _).trans
    obtain ⟨m,hm⟩ := lt_omega0.mp (div_opow_log_lt b one_lt_omega0)
    change b / k = m at hm
    unfold block
    rw [mod_eq_zero_of_dvd hd, zero_nadd, hm, nadd_nat, mul_add,
      div_mul_cancel hk hd, ← hm, add_assoc, div_add_mod]
  rw [← inf_nadd] at h
  have eq : infPart (a ♯ b) = infPart (infPart a ♯ b) := by
    rw [inf_nadd, inf_nadd, show infPart (infPart a) = infPart a from
      div_mul_cancel omega0_ne_zero ⟨_,rfl⟩]
  exact h.trans (eq.le.trans (inf_mono (he.trans (add_le_add_right (inf_le a) _))))

/- Order comparison for the three transformations in the written proof:
finite changes within a term, ordinal concatenation, regrouping finite runs.
A limit is described by its cofinal cuts, avoiding a choice of cofinality. -/
inductive Edits : Ordinal.{u} → Ordinal.{u} → Prop
  | same (a) : Edits a a
  | finite (a b : ℕ) : Edits a b
  | join {a b c d} : Edits a b → Edits c d → Edits (a+c) (b+d)
  | rev {a b} : Edits a b → Edits b a
  | chain {a b c} : Edits a b → Edits b c → Edits a c
  | limit {a b} (ha : IsLimit a) (hb : IsLimit b)
      (f : Set.Iio a → Set.Iio b) (g : Set.Iio b → Set.Iio a)
      (p : Set.Iio a → Ordinal.{u}) (q : Set.Iio b → Ordinal.{u})
      (hp : ∀ i, i.val ≤ p i) (hq : ∀ j, j.val ≤ q j)
      (left : ∀ i, Edits (p i) (f i).val)
      (right : ∀ j, Edits (g j).val (q j)) : Edits a b

theorem finite_below_limit {a b : O} (hb : IsLimit b) (h : a < b) (n : ℕ) :
    a + n < b := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hb.succ_lt ih

theorem limit_transfer {a b c : O} (hb : IsLimit b) (h : a < b)
    (hc : infPart c = infPart a) : c < b := by
  obtain ⟨n,hn⟩ := split c
  rw [← hn,hc]
  exact finite_below_limit hb ((inf_le a).trans_lt h) n

theorem inf_join (a b : O) : infPart (a+b) = infPart (infPart a + infPart b) := by
  obtain ⟨n,hn⟩ := split a
  obtain ⟨m,hm⟩ := split b
  conv => lhs; rw [← hm, ← add_assoc, inf_add_nat, ← hn, add_assoc]
  clear hn
  rcases noLast b with h|h
  · rw [h,add_zero,add_zero,inf_add_nat]
  · have he : (n : O) + infPart b = infPart b := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_assoc, one_add_of_omega0_le (omega0_le_of_isLimit h), ih]
    rw [he]

theorem Edits.sound {a b : O} (h : Edits a b) : infPart a = infPart b := by
  induction h with
  | same => rfl
  | finite a b => simp [infPart,div_eq_zero_of_lt (nat_lt_omega0 a),
      div_eq_zero_of_lt (nat_lt_omega0 b)]
  | join _ _ ih jh => rw [inf_join,ih,jh,← inf_join]
  | rev _ ih => exact ih.symm
  | chain _ _ ih jh => exact ih.trans jh
  | @limit a b ha hb f g p q hp hq _ _ ih jh =>
    have hab : a ≤ b := by
      apply (limit_le ha).mpr
      intro i hi
      exact (hp ⟨i,hi⟩).trans (limit_transfer hb (f _).property (ih _)).le
    have hba : b ≤ a := by
      apply (limit_le hb).mpr
      intro j hj
      exact (hq ⟨j,hj⟩).trans (limit_transfer ha (g _).property (jh _).symm).le
    rw [le_antisymm hab hba]

/- A scan lists the keys of a set in a common order. The rank of an absent
key is its insertion cut. No boundedness of the ambient key order is needed. -/
structure Scan {K : Type v} (r : K → K → Prop) (keys : Set K) where
  size : Ordinal.{u}
  before : K → Ordinal.{u}
  bound : ∀ x, before x ≤ size
  mono : ∀ x y, r x y → before x ≤ before y
  step : ∀ x y, x ∈ keys → r x y → before x < before y
  inside : ∀ x ∈ keys, before x < size
  ordered : ∀ x ∈ keys, ∀ y ∈ keys, before x < before y → r x y
  full : ∀ i < size, ∃ x ∈ keys, before x = i

theorem Scan.merge {K : Type v} {r : K → K → Prop} {A B S : Set K}
    (x : Scan.{u} r A) (y : Scan.{u} r B) (z : Scan.{u} r S)
    (cov : S ⊆ A ∪ B) : z.size ≤ x.size ♯ y.size := by
  have rank : ∀ i : Ordinal.{u}, ∀ a ∈ S, z.before a = i → i ≤ x.before a ♯ y.before a := by
    intro i
    induction i using Ordinal.induction with
    | h i ih =>
      intro a ha he
      apply le_of_not_gt
      intro hlt
      obtain ⟨b,hb,hb'⟩ := z.full _ (hlt.trans_le (he ▸ (z.bound a)))
      have hba := z.ordered b hb a ha (by rw [hb',he]; exact hlt)
      have hi := ih _ hlt b hb hb'
      rcases cov hb with hx|hy
      · exact (not_lt_of_ge hi) (nadd_lt_nadd_of_lt_of_le (x.step b a hx hba) (y.mono b a hba))
      · exact (not_lt_of_ge hi) (nadd_lt_nadd_of_le_of_lt (x.mono b a hba) (y.step b a hy hba))
  apply le_of_not_gt
  intro hlt
  obtain ⟨a,ha,he⟩ := z.full _ hlt
  have hi := rank _ a ha he
  rcases cov ha with hx|hy
  · exact (not_lt_of_ge hi) (nadd_lt_nadd_of_lt_of_le (x.inside a hx) (y.bound a))
  · exact (not_lt_of_ge hi) (nadd_lt_nadd_of_le_of_lt (x.bound a) (y.inside a hy))

/-- Prefixes are tagged separately from terminal coefficient marks.
Only the latter carry a natural-number position. -/
inductive Key (E P : Type v)
  | start (p : P)
  | term (e : E) (n : ℕ)

variable {E P : Type v}
structure Support (E : Type v) where
  active : Set E
  nonDyadic : Set E

def keys (pref : E → Set P) (s : Support E) : Set (Key E P)
  | .start p => ∃ e ∈ s.active, p ∈ pref e
  | .term e n => e ∈ s.active ∧ (n = 0 ∨ e ∈ s.nonDyadic)

structure Collects (a b c : Support E) : Prop where
  support : c.active ⊆ a.active ∪ b.active
  coeff : c.active ∩ c.nonDyadic ⊆ a.active ∩ a.nonDyadic ∪ b.active ∩ b.nonDyadic

theorem Collects.cover {a b c : Support E} (h : Collects a b c) (pref : E → Set P) :
    keys pref c ⊆ keys pref a ∪ keys pref b := by
  rintro (p|⟨e,n⟩) hk
  · obtain ⟨e,he,hp⟩ := hk
    rcases h.support he with ha|hb
    · exact Or.inl ⟨e,ha,hp⟩
    · exact Or.inr ⟨e,hb,hp⟩
  · obtain ⟨he,hn⟩ := hk
    rcases hn with rfl|hn
    · rcases h.support he with ha|hb
      · exact Or.inl ⟨ha,Or.inl rfl⟩
      · exact Or.inr ⟨hb,Or.inl rfl⟩
    · rcases h.coeff (show e ∈ c.active ∩ c.nonDyadic from ⟨he,hn⟩) with ha|hb
      · exact Or.inl ⟨ha.1,Or.inr ha.2⟩
      · exact Or.inr ⟨hb.1,Or.inr hb.2⟩

/-- Partial sums for two decompositions with a common index ordinal.
Only cuts through the last index are relevant. -/
structure Cuts (n : Ordinal.{u}) where
  atCut : Ordinal.{u} → Ordinal.{u}
  first : atCut 0 = 0
  inc : ∀ i j, i < j → j ≤ n → atCut i < atCut j
  cofinal : ∀ j ≤ n, IsLimit j → ∀ a < atCut j, ∃ i < j, a ≤ atCut i

theorem Cuts.atLimit {n : O} (f : Cuts n) {j : O} (hj : j ≤ n) (h : IsLimit j) :
    IsLimit (f.atCut j) := by
  constructor
  · exact (lt_of_le_of_lt (Ordinal.zero_le _) (f.inc 0 j h.pos hj)).ne'
  · intro a ha
    obtain ⟨i,hi,hai⟩ := f.cofinal _ hj h _ ha
    exact (succ_le_of_lt (hai.trans_lt (f.inc i _ (lt_succ _) ((h.succ_lt hi).le.trans hj)))).trans_lt
      (f.inc _ j (h.succ_lt hi) hj)

structure Parallel {n : Ordinal.{u}} (f g : Cuts n)
    (rel : Ordinal.{u} → Ordinal.{u} → Prop) : Prop where
  step : ∀ i < n, ∃ a b, f.atCut (succ i) = f.atCut i + a ∧
    g.atCut (succ i) = g.atCut i + b ∧ rel a b

theorem Parallel.compare {n : O} {f g : Cuts n} {rel : O → O → Prop}
    (s : Parallel f g rel) (localEdit : ∀ a b, rel a b → Edits a b) :
    Edits (f.atCut n) (g.atCut n) := by
  suffices h : ∀ j ≤ n, Edits (f.atCut j) (g.atCut j) from h n le_rfl
  intro j
  induction j using Ordinal.induction with
  | h j ih =>
    intro hj
    rcases zero_or_succ_or_limit j with rfl|⟨i,rfl⟩|hl
    · rw [f.first,g.first]
      exact .same _
    · obtain ⟨a,b,ha,hb,hab⟩ := s.step i (lt_of_lt_of_le (lt_succ i) hj)
      rw [ha,hb]
      exact .join (ih i (lt_succ i) ((le_succ i).trans hj)) (localEdit _ _ hab)
    · choose p hp ep using fun x : Set.Iio (f.atCut j) => f.cofinal j hj hl x.val x.property
      choose q hq eq using fun x : Set.Iio (g.atCut j) => g.cofinal j hj hl x.val x.property
      exact .limit (f.atLimit hj hl) (g.atLimit hj hl)
        (fun x => ⟨_,g.inc _ _ (hp x) hj⟩) (fun x => ⟨_,f.inc _ _ (hq x) hj⟩)
        (fun x => f.atCut (p x)) (fun x => g.atCut (q x))
        ep eq (fun x => ih _ (hp x) ((hp x).le.trans hj))
        (fun x => ih _ (hq x) ((hq x).le.trans hj))

/-- Expand each point into a nonempty finite consecutive group. -/
def Groups (count total : Ordinal.{u}) : Prop :=
  ∃ f : Cuts count, f.atCut count = total ∧
    ∀ i < count, ∃ m : ℕ, f.atCut (succ i) = f.atCut i + m

theorem Groups.compare {count total : O} (h : Groups count total) : Edits count total := by
  obtain ⟨f,rfl,hs⟩ := h
  let g : Cuts count := ⟨id,rfl,fun _ _ h _ => h,fun _ _ _ a ha => ⟨a,ha,le_rfl⟩⟩
  have e : Parallel g f Edits := by
    constructor
    intro i hi
    obtain ⟨m,hm⟩ := hs i hi
    exact ⟨1,m,rfl,hm,by simpa only [Nat.cast_one] using Edits.finite 1 m⟩
  exact e.compare (fun _ _ h => h)

/-- The only imbalances allowed in one term: finitely many initial minus
runs are adjusted by reduction, a final plus may be left unmatched,
and the coefficient may append any finite tail or an ω-tail. -/
structure Piece (marks runs : Ordinal.{u}) where
  common : Ordinal.{u}
  pre : ℕ
  post : ℕ
  last : ℕ
  monoRuns : Ordinal.{u}
  dyadic : Bool
  tail : ℕ
  mark_eq : marks = (pre + common) + (if dyadic then 1 else W)
  pair_runs : Groups ((post + common) + last) monoRuns
  run_eq : runs = monoRuns + (if dyadic then (tail : O) else W)

theorem Piece.compare {m r : O} (p : Piece m r) : Edits m r := by
  obtain ⟨common,pre,post,last,monoRuns,dyadic,tail,hm,hg,hr⟩ := p
  rw [hm,hr]
  apply Edits.join
  · apply Edits.chain _ hg.compare
    have t := Edits.join (Edits.join (Edits.finite pre post) (.same common))
      (Edits.finite 0 last)
    simpa only [Nat.cast_zero,add_zero] using t
  · cases dyadic
    · exact .same _
    · simpa only [Nat.cast_one] using Edits.finite 1 tail

/-- Zero or finitely many monochromatic summands cannot be extrapolated to
an infinite constant run. The argument uses only the exponent lengths. -/
theorem no_infinite_descent (len : ℕ → O)
    (next_prefix : ∀ i, len (i+1) < len i) : False :=
  by
    have aux : ∀ a : O, ∀ i, len i = a → False := by
      intro a
      induction a using Ordinal.induction with
      | h a ih =>
        intro i hi
        exact ih _ (hi ▸ next_prefix i : len (i+1) < a) (i+1) rfl
    exact aux _ 0 rfl

/-- A sign word, padded with the end marker for lexicographic comparison.
The order of symbols is minus (0), end (1), plus (2). -/
structure Word where
  len : Ordinal.{u}
  plus : Ordinal.{u} → Bool

namespace Word
variable {x y z : Word.{u}} {i j : Ordinal.{u}}

def sym (x : Word.{u}) (i : Ordinal.{u}) : ℕ :=
  if i < x.len then (if x.plus i then 2 else 0) else 1

def Below (x y : Word.{u}) :=
  ∃ i, (∀ j < i, x.sym j = y.sym j) ∧ x.sym i < y.sym i

def Through (x y : Word.{u}) (i : Ordinal.{u}) := ∀ j ≤ i, x.sym j = y.sym j

theorem Through.shorten (h : Through x y i) (hj : j ≤ i) : Through x y j :=
  fun _ hk => h _ (hk.trans hj)

/-- A witness sharing through a later minus always covers earlier minuses. -/
theorem shared_initial {previous : Set Word.{u}} (hj : j ≤ i)
    (h : ∃ z ∈ previous, Through x z i) : ∃ z ∈ previous, Through x z j := by
  obtain ⟨z,hz,hxz⟩ := h
  exact ⟨z,hz,hxz.shorten hj⟩

/-- Every extension of a prefix through a downward departure is smaller. -/
theorem below_of_departure (h : ∀ j < i, x.sym j = y.sym j)
    (hl : x.sym i < y.sym i) (hxz : Through x z i) : Below z y :=
  ⟨i,fun j hj => (hxz j hj.le).symm.trans (h j hj), by rw [← hxz i le_rfl]; exact hl⟩

theorem asymmetric (h : Below x y) (g : Below y x) : False := by
  obtain ⟨i,hi,li⟩ := h
  obtain ⟨j,hj,lj⟩ := g
  rcases lt_trichotomy i j with e|rfl|e
  · exact li.ne (hj i e).symm
  · exact li.asymm lj
  · exact lj.ne (hi j e).symm

theorem convex (h : Below x y) (g : Below y z) (p : Through x z i) :
    Through x y i := by
  obtain ⟨j,hj,lj⟩ := h
  rcases lt_or_ge i j with e|e
  · exact fun k hk => hj k (hk.trans_lt e)
  · exact (asymmetric g (below_of_departure hj lj (p.shorten e))).elim

/-- If the preceding coefficient was dyadic, a monochrome contribution
leaves no new minus. Rule I must then cover every minus. -/
structure MonoStep (x y : Word.{u}) : Prop where
  down : Below x y
  shared : ∀ i, x.sym i = 0 → ∃ z, ¬ Below z y ∧ Through x z i

theorem MonoStep.shorter (h : MonoStep x y) : x.len < y.len := by
  obtain ⟨i,hi,hl⟩ := h.down
  have hn : x.sym i ≠ 0 := by
    intro he
    obtain ⟨z,hz,hxz⟩ := h.shared i he
    exact hz (below_of_departure hi hl hxz)
  have hx : ¬ i < x.len := by
    intro hi'
    simp only [sym, if_pos hi'] at hn hl
    split_ifs at hn hl <;> omega
  have hy : i < y.len := by
    by_contra e
    simp [sym,hx,e] at hl
  exact (le_of_not_gt hx).trans_lt hy

end Word

/-- Among the fragments of a single run, any two consecutive interior
fragments are whole monochromatic terms. Their exponents are strictly
decreasing in length. End fragments need not be whole. -/
structure RunJoin (count raw : Ordinal.{u}) where
  boundaries : Cuts count
  finalCut : boundaries.atCut count = raw
  width : Ordinal.{u} → Ordinal.{u}
  next : ∀ i < count, boundaries.atCut (succ i) = boundaries.atCut i + width i
  exponents : Ordinal.{u} → ℕ → Word.{u}
  interior : ∀ i < count, ∀ n : ℕ, (↑(n+3) : Ordinal.{u}) < width i →
    Word.MonoStep (exponents i (n+1)) (exponents i n)

theorem RunJoin.finite {count raw : O} (h : RunJoin count raw) : Groups count raw := by
  refine ⟨h.boundaries,h.finalCut,?_⟩
  intro i hi
  have hw : h.width i < W := by
    by_contra! hle
    exact no_infinite_descent (fun n => (h.exponents i n).len) (fun n =>
      (h.interior i hi n ((nat_lt_omega0 _).trans_le hle)).shorter)
  obtain ⟨n,hn⟩ := lt_omega0.mp hw
  exact ⟨n,by rw [h.next i hi,hn]⟩

/-- Term cuts before boundary merging, finite groups merged into global
runs, and global runs grouped into pairs. -/
structure Grouping (marks pairs : Ordinal.{u}) where
  n : Ordinal.{u}
  left : Cuts n
  right : Cuts n
  raw : left.atCut n = marks
  terms : Parallel left right (fun a b => Nonempty (Piece a b))
  merged : Ordinal.{u}
  joins : RunJoin merged (right.atCut n)
  pairsOfRuns : Groups pairs merged

theorem Grouping.compare {m p : O} (g : Grouping m p) : Edits m p := by
  rw [← g.raw]
  exact .chain (g.terms.compare (fun _ _ h => h.some.compare))
    (.chain (.rev g.joins.finite.compare) (.rev g.pairsOfRuns.compare))

/-- A coherent record of the sign expansion of one normal form.
The second field describes the term cuts and the finite run partitions. -/
structure Expansion (pref : E → Set P) (r : Key E P → Key E P → Prop)
    (s : Support E) (count : Ordinal.{u}) where
  scan : Scan.{u} r (keys pref s)
  grouping : Grouping scan.size count

variable {pref : E → Set P} {r : Key E P → Key E P → Prop}
variable {sa sb sc : Support E} {a b c : Ordinal.{u}}

/-- (1) for normal-form expansions. -/
theorem infinite_bound (A : Expansion pref r sa a) (B : Expansion pref r sb b)
    (C : Expansion pref r sc c) (h : Collects sa sb sc) :
    infPart c ≤ infPart a ♯ infPart b := by
  rw [← A.grouping.compare.sound, ← B.grouping.compare.sound, ← C.grouping.compare.sound, ← inf_nadd]
  exact inf_mono (A.scan.merge B.scan C.scan (h.cover pref))

/-- (2) and the upper half of (3). -/
theorem strict_bound (A : Expansion pref r sa a) (B : Expansion pref r sb b)
    (C : Expansion pref r sc c) (h : Collects sa sb sc) :
    c < (a ♯ b) + W := (equivalent a b c).mp (infinite_bound A B C h)

theorem uniform_bound (A : Expansion pref r sa a) (B : Expansion pref r sb b)
    (C : Expansion pref r sc c) (h : Collects sa sb sc) :
    c ≤ (a ♯ b) ♯ W := (strict_bound A B C h).le.trans (add_le_nadd _ _)

/-- (5) with actual Mathlib Cantor exponents, including empty positive support. -/
theorem ordinary_bound (A : Expansion pref r sa a) (B : Expansion pref r sb b)
    (C : Expansion pref r sc c) (h : Collects sa sb sc)
    (hs : separated a b) : c < a + b + W :=
  separated_bound hs (infinite_bound A B C h)

/-- Three decreasing, prefix-disjoint positive terms with alternating
exponent tails of lengths κ, κ, λ. The two inputs take positions 1,3
and 2 respectively. Each tail starts after a nonempty finite head. -/
def headTail (n : ℕ) (d : O) := (n : O) + W ^ d

def crosses (a b : O) := ∃ p ∈ CNF W a, ∃ q ∈ CNF W b, 0 < p.1 ∧ p.1 < q.1

theorem tail_cross {d e : O} (hd : 0 < d) (he : d < e) :
    crosses (W ^ e + W ^ d) (W ^ e) := by
  have hk := opow_pos e omega0_pos
  have hl := opow_pos d omega0_pos
  have hlt := (opow_lt_opow_iff_right one_lt_omega0).mpr he
  have hlog : log W (W ^ e + W ^ d) = e := by
    simpa using log_opow_mul_add one_lt_omega0 (one_ne_zero : (1 : O) ≠ 0) hlt
  have hm : (W ^ e + W ^ d) % W ^ e = W ^ d := by
    simpa [mod_eq_of_lt hlt] using mul_add_mod_self (W ^ e) 1 (W ^ d)
  have hp : 0 < W ^ e + W ^ d := hk.trans_le (le_add_right _ _)
  unfold crosses
  rw [CNF_ne_zero hp.ne', hlog, hm, CNF_ne_zero hl.ne', CNF_ne_zero hk.ne',
    log_opow one_lt_omega0, log_opow one_lt_omega0]
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), _,
    List.mem_cons_self _ _, hd, he⟩

theorem interleaved (xi : O) :
    let d := succ xi
    let e := succ d
    let x := headTail 1 e + headTail 1 d
    let y := headTail 1 e
    let z := headTail 1 e + headTail 1 e + headTail 1 d
    y < x ∧ crosses x y ∧ x + y + xi < z := by
  intro d e x y z
  have hd : 0 < d := Ordinal.succ_pos _
  have he : d < e := lt_succ _
  have hl := (opow_lt_opow_iff_right one_lt_omega0).mpr he
  have hxi : xi < W ^ d := (lt_opow_iff_log_lt' one_lt_omega0 hd.ne').mpr
    ((log_le_self _ xi).trans_lt (lt_succ xi))
  have h1 := one_lt_omega0.trans_le (show W ≤ W ^ d by
    simpa only [opow_one] using opow_le_opow_right omega0_pos (one_le_iff_pos.mpr hd))
  unfold x y z headTail
  rw [Nat.cast_one, add_omega0_opow (h1.trans hl), add_omega0_opow h1]
  refine ⟨?_,tail_cross hd he,?_⟩
  · simpa only [add_zero] using add_lt_add_left (opow_pos d omega0_pos) (W ^ e)
  · rw [add_assoc (W ^ e) (W ^ d), add_omega0_opow hl]
    exact add_lt_add_left hxi _

/- Finite interleavings. An atom contributes one constant run, or a
positive monomial with exponent (+^k -) followed by ω^(succ d) copies of
+-. Successively shorter positive initial runs give decreasing exponents,
no shared minus and no reduction. Taking sublists preserves this property.
The state none means start of word or a limit with no final run. -/
inductive Atom where
  | plus
  | minus
  | long (d : Ordinal.{u})

open Atom

def readWord : Option Bool → List Atom.{u} → Ordinal.{u}
  | _, [] => 0
  | last, plus :: l => (if last = some true then 0 else 1) + readWord (some true) l
  | last, minus :: l => (if last = none then 1 else 0) + readWord (some false) l
  | last, long d :: l =>
      ((if last = some true then 0 else 1) + W ^ succ d) + readWord none l

def stripes : ℕ → List Atom.{u}
  | 0 => []
  | n+1 => plus :: minus :: stripes n

def positives : Atom.{u} → Bool
  | plus => true
  | _ => false

theorem stripe_count (n : ℕ) (last : Option Bool) (h : last ≠ some true) :
    readWord.{u} last (stripes n) = n := by
  induction n generalizing last with
  | zero => simp [stripes,readWord]
  | succ n ih =>
    simp [stripes, readWord, h, ih (some false) (by decide)]

theorem stripe_left (n : ℕ) : readWord.{u} (some true)
    ((stripes n).filter positives) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stripes,List.filter_cons,positives,readWord,ih]

theorem stripe_right (n : ℕ) : readWord.{u} (some false)
    ((stripes n).filter (fun a => !positives a)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stripes,List.filter_cons,show positives plus = true from rfl,
      show positives minus = false from rfl, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte,readWord,reduceCtorEq,ih,zero_add]

theorem fixed_counts (n : ℕ) :
    readWord.{u} none ((stripes (n+1)).filter positives) = 1 ∧
    readWord.{u} none ((stripes (n+1)).filter (fun a => !positives a)) = 1 ∧
    readWord.{u} none (stripes (n+1)) = ↑(n+1) := by
  refine ⟨?_,?_,stripe_count _ _ (by decide)⟩
  · simp only [stripes, List.filter_cons, show positives plus = true from rfl,
      show positives minus = false from rfl, ↓reduceIte, Bool.false_eq_true,
      readWord, reduceCtorEq, stripe_left, add_zero]
  · simp only [stripes, List.filter_cons, show positives plus = true from rfl,
      show positives minus = false from rfl, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, readWord, stripe_right, add_zero]

/-- The sign-expansion interface for the finite witnesses. The index k denotes
k+1 initial plus signs. For short atoms take ±ω^(k+1). For long d take a
monomial of coefficient 1 with the exponent described above. -/
structure FiniteWords {X : Type v} [AddCommMonoid X] (phi : X → Ordinal.{u}) where
  term : ℕ → Atom.{u} → X
  evaluate : ∀ l : List (ℕ × Atom.{u}), l.Pairwise (fun a b => a.1 > b.1) →
    phi ((l.map (fun x => term x.1 x.2)).sum) = readWord none (l.map Prod.snd)

variable {X : Type v} [AddCommMonoid X] {phi : X → Ordinal.{u}}

def number : List Atom.{u} → List (ℕ × Atom.{u})
  | [] => []
  | a::l => (l.length,a) :: number l

theorem number_lt (l : List Atom.{u}) : ∀ x ∈ number l, x.1 < l.length := by
  induction l with
  | nil => simp [number]
  | cons a l ih =>
    simp only [number,List.mem_cons,List.length_cons]
    rintro x (rfl|hx)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih _ hx)

theorem number_order (l : List Atom.{u}) :
    (number l).Pairwise (fun a b => a.1 > b.1) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih => exact List.Pairwise.cons (number_lt l) ih

theorem number_snd (l : List Atom.{u}) : (number l).map Prod.snd = l := by
  induction l <;> simp_all [number]

theorem realise (F : FiniteWords phi) (l : List Atom.{u}) (f : ℕ × Atom.{u} → Bool) :
    ∃ x y, phi x = readWord none (((number l).filter f).map Prod.snd) ∧
      phi y = readWord none (((number l).filter (fun t => !f t)).map Prod.snd) ∧
      phi (x+y) = readWord none l := by
  let ev := fun t : ℕ × Atom.{u} => F.term t.1 t.2
  have join : ∀ z : List (ℕ × Atom.{u}),
      ((z.filter f).map ev).sum + ((z.filter (fun t => !f t)).map ev).sum = (z.map ev).sum := by
    intro z
    induction z with
    | nil => simp
    | cons a z ih =>
      cases h : f a <;> simp [List.filter_cons,h, ← ih,add_assoc,add_left_comm,add_comm]
  refine ⟨_, _, F.evaluate _ ((number_order l).filter f),
    F.evaluate _ ((number_order l).filter (fun t => !f t)), ?_⟩
  rw [join (number l), F.evaluate _ (number_order l), number_snd]


theorem fixed_inputs (F : FiniteWords phi) (n : ℕ) :
    ∃ x y, phi x = 1 ∧ phi y = 1 ∧ phi (x+y) = ↑(n+1) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := realise F (stripes (n+1)) (fun t => positives t.2)
  have filter_eq (f : Atom.{u} → Bool) (l : List Atom.{u}) :
      ((number l).filter (fun t => f t.2)).map Prod.snd = l.filter f := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : f a <;> simp [number,List.filter_cons,h,ih]
  rw [filter_eq positives] at hx
  rw [filter_eq (fun t => !positives t)] at hy
  obtain ⟨u,v,w⟩ := fixed_counts.{u} n
  exact ⟨x,y,hx.trans u,hy.trans v,hxy.trans w⟩

def Uniform (phi : X → Ordinal.{u}) (xi : Ordinal.{u}) :=
  ∀ x y, phi (x+y) ≤ (phi x ♯ phi y) ♯ xi

theorem necessary (F : FiniteWords phi) {xi : O} (h : Uniform phi xi) : W ≤ xi := by
  by_contra! hs
  obtain ⟨n,rfl⟩ := lt_omega0.mp hs
  obtain ⟨x,y,hx,hy,hxy⟩ := fixed_inputs F (n+2)
  specialize h x y
  rw [hx,hy,hxy,nadd_nat,nadd_one, ← Ordinal.add_one_eq_succ] at h
  have bad : n+2+1 ≤ 1+1+n := by exact_mod_cast h
  omega

theorem absorption (F : FiniteWords phi) (xi : O) :
    ∃ x y, phi y < phi x ∧ crosses (phi x) (phi y) ∧ phi x + phi y + xi < phi (x+y) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := realise F [long (succ xi),long (succ xi),long xi]
    (fun t => t.1 != 1)
  refine ⟨x,y,?_⟩
  rw [hx,hy,hxy]
  simpa [number,readWord,headTail,add_assoc] using interleaved xi

/- Coefficientwise addition in the normal form. D describes the dyadic
coefficients, used here only through zero and closure under addition. -/
section Coeff
variable {R : Type*} [AddZeroClass R]

def supp (D : R → Prop) (v : E → R) : Support E :=
  ⟨{e | v e ≠ 0}, {e | ¬ D (v e)}⟩

theorem collect_coefficients {D : R → Prop} (dz : D 0)
    (da : ∀ x y, D x → D y → D (x+y)) (f g : E → R) :
    Collects (supp D f) (supp D g) (supp D (f+g)) := by
  constructor
  · intro e he
    change f e + g e ≠ 0 at he
    change f e ≠ 0 ∨ g e ≠ 0
    by_contra! h
    exact he (by rw [h.1,h.2,zero_add])
  · intro e he
    have hn : ¬ D (f e + g e) := he.2
    by_cases hf : D (f e)
    · have hg : ¬ D (g e) := fun h => hn (da _ _ hf h)
      exact Or.inr ⟨fun eq => hg (by rw [eq]; exact dz),hg⟩
    · exact Or.inl ⟨fun eq => hf (by rw [eq]; exact dz),hf⟩

/-- Data to be supplied by a sign-expansion implementation. No upper
bound, sharpness inequality or ordinal-arithmetic rule is a field. -/
structure Presentation (phi : X → Ordinal.{u}) (E P : Type v) (R : Type*) [AddZeroClass R] where
  dy : R → Prop
  zero : dy 0
  closed : ∀ x y, dy x → dy y → dy (x+y)
  coeff : X → E → R
  add : ∀ x y, coeff (x+y) = coeff x + coeff y
  starts : E → Set P
  order : Key E P → Key E P → Prop
  expand : ∀ x, Expansion starts order (supp dy (coeff x)) (phi x)
  examples : FiniteWords phi

theorem five (G : Presentation phi E P R) :
    (∀ x y, infPart (phi (x+y)) ≤ infPart (phi x) ♯ infPart (phi y)) ∧
    (∀ x y, phi (x+y) < (phi x ♯ phi y) + W) ∧
    IsLeast {xi | Uniform phi xi} W ∧
    (∀ xi, ∃ x y, phi y < phi x ∧ crosses (phi x) (phi y) ∧
      phi x + phi y + xi < phi (x+y)) ∧
    (∀ x y, separated (phi x) (phi y) → phi (x+y) < phi x + phi y + W) := by
  have h (x y : X) : Collects (supp G.dy (G.coeff x)) (supp G.dy (G.coeff y))
      (supp G.dy (G.coeff (x+y))) := by
    rw [G.add]
    exact collect_coefficients G.zero G.closed _ _
  exact ⟨fun x y => infinite_bound (G.expand x) (G.expand y) (G.expand _) (h x y),
    fun x y => strict_bound (G.expand x) (G.expand y) (G.expand _) (h x y),
    ⟨fun x y => uniform_bound (G.expand x) (G.expand y) (G.expand _) (h x y),
      fun _ hu => necessary G.examples hu⟩,
    absorption G.examples,
    fun x y => ordinary_bound (G.expand x) (G.expand y) (G.expand _) (h x y)⟩
end Coeff

/-- Explicit specialization. The presentation parameter is essential:
Mathlib 4.13 does not supply a sign-expansion map for its quotient. -/
theorem onSurreal {R : Type*} [AddZeroClass R]
    {p : Surreal.{u} → Ordinal.{u}}
    (G : Presentation p Word.{u} Word.{u} R) :
    (∀ x y, infPart (p (x+y)) ≤ infPart (p x) ♯ infPart (p y)) ∧
    (∀ x y, p (x+y) < (p x ♯ p y) + W) ∧
    IsLeast {xi | Uniform p xi} W ∧
    (∀ xi, ∃ x y, p y < p x ∧ crosses (p x) (p y) ∧
      p x + p y + xi < p (x+y)) ∧
    (∀ x y, separated (p x) (p y) → p (x+y) < p x + p y + W) :=
  five G

end Dissertation.B045
