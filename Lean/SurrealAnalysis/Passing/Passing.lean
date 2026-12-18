import SurrealAnalysis.Translation.TranslationCells
import SurrealAnalysis.Ordinals.OmegaMap

/-! Passing Theorem 1 on the surreal quotient. Index x e means that x is
in the Archimedean class represented by ω^e. No coefficient or tail
restrictions enter the passing criterion. -/
noncomputable section
universe u
namespace Dissertation.Passing
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B049 Dissertation.SurdReview
open Dissertation.B060 (length le_length length_ordinal)
open scoped NaturalOps
local notation "ι" => Ordinal.toSurreal

variable {x y a b e f : Surreal.{u}} {n : Ordinal.{u}}

def Index (x e : Surreal.{u}) := Dom x (omegaMap e) ∧ Dom (omegaMap e) x
def Red (b a : Surreal.{u}) := b < a ∧ SharedMinus b a
def MinusAfter (n : Ordinal.{u}) (e : Surreal.{u}) :=
  (∀ j < n, (word e).sym j = 2) ∧ (word e).sym n = 0

theorem index_exists (hx : x ≠ 0) : ∃ e, Index x e := by
  obtain ⟨d,p,q⟩ := Scale.exists_scale hx
  exact ⟨power d, by rw [Index,scale_value]; exact ⟨p,q⟩⟩

theorem om_pos (e : Surreal.{u}) : 0 < omegaMap e := (onto e).choose.pos

theorem step (h : e < f) : ¬ Dom (omegaMap f) (omegaMap e) := by
  apply Scale.smaller (e := (onto e).choose) (f := (onto f).choose)
  apply power_lt.mp
  rwa [(onto e).choose_spec,(onto f).choose_spec]

theorem index_unique (p : Index x e) (q : Index x f) : e = f :=
  le_antisymm (le_of_not_gt fun h => step h (p.2.trans q.1))
    (le_of_not_gt fun h => step h (q.2.trans p.1))

theorem cmp (hy : 0 < y) (p : Index x e) (q : Index y f)
    (ef : e < f) : x < y :=
  lt_of_not_ge fun l => step ef (q.2.trans ((posDom hy.le l).trans p.1))

theorem cast (k : ℕ) : ι (k : Ordinal.{u}) = (k : Surreal.{u}) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← Order.succ_eq_add_one,emb_succ,ih]

/-- A positive ordinal below ω^n is bounded by a finite multiple of
a power with smaller exponent, including for n a limit. -/
theorem cofinal {g : Ordinal.{u}} (pos : 0 < g) (h : g < omega0 ^ n) :
    ∃ p < n, Dom (ι g) (ι (omega0 ^ p)) := by
  let p := log omega0 g
  let k := omega0 ^ p
  have hk : k ≠ 0 := (opow_pos _ omega0_pos).ne'
  have fin : g / k < omega0 := div_opow_log_lt g one_lt_omega0
  obtain ⟨m,hm⟩ := lt_omega0.mp fin
  have l : g < k * ((m+1 : ℕ) : Ordinal.{u}) := by
    rw [← div_lt hk,hm,Nat.cast_succ,← Order.succ_eq_add_one]
    exact Order.lt_succ _
  have r := toSurreal.monotone (l.le.trans (mul_le_nmul _ _))
  rw [emb_mul,cast,mul_comm] at r
  refine ⟨p,(lt_opow_iff_log_lt one_lt_omega0 pos.ne').mp h,m+1,?_⟩
  rw [abs_of_nonneg (nonneg g),abs_of_nonneg (nonneg _)]
  exact r

theorem omega_ordinal (n : Ordinal.{u}) : omegaMap (ι n) = ι (omega0 ^ n) := by
  induction n using Ordinal.induction with
  | h n ih =>
    let x := omegaMap (ι n)
    have l : length x ≤ omega0 ^ n := by
      simpa only [length_ordinal] using omega_upper (ι n)
    have a : alpha x = omega0 ^ n := by
      refine (cell _ _).mpr ⟨(le_length x).trans (toSurreal.monotone l),?_⟩
      intro g hg
      rcases (Ordinal.zero_le g).eq_or_lt with rfl|gp
      · rw [emb_zero]; exact om_pos _
      obtain ⟨p,pn,hp⟩ := cofinal gp hg
      rw [← ih _ pn] at hp
      exact lt_of_not_ge fun h => step (toSurreal.strictMono pn)
        ((posDom (om_pos _).le h).trans hp)
    change x = _
    rw [← a]
    apply (major x).eq_of_not_lt
    intro lt
    have m := first_minus x lt
    rw [symbol,if_neg (not_lt_of_ge (l.trans_eq a.symm))] at m
    cases m

theorem ordinal_index (n : Ordinal.{u}) : Index (ι (omega0 ^ n)) (ι n) := by
  rw [Index,omega_ordinal]
  exact ⟨Dom.refl _,Dom.refl _⟩

theorem cell_test : Red b a ↔ b < a ∧ a < ι (alpha b) := by
  constructor
  · rintro ⟨ba,h⟩
    exact ⟨ba,lt_of_not_ge fun l => (shared_cell ba).mp h ⟨_,major b,l⟩⟩
  · rintro ⟨ba,h⟩
    refine ⟨ba,(shared_cell ba).mpr ?_⟩
    rintro ⟨g,u,v⟩
    exact h.not_le ((toSurreal.monotone (least u)).trans v)

theorem minus_iff : MinusAfter n e ↔ alpha e = n ∧ e < ι n := by
  constructor
  · rintro ⟨p,m⟩
    obtain ⟨l,h⟩ := minus_limit e m
    have r : alpha e = n := l.eq_of_not_lt (fun lt =>
      (by decide : (2:ℕ) ≠ 0) ((p _ lt).symm.trans (first_minus _ h)))
    exact ⟨r,h.trans_eq (congrArg _ r)⟩
  · rintro ⟨rfl,l⟩
    exact ⟨fun _ h => first_plus _ h,first_minus _ l⟩

theorem ppos (n : Ordinal.{u}) : 0 < ι (omega0 ^ n) := by
  rw [← omega_ordinal]; exact om_pos _

/-- The first plus run of a positive number reaches ω^n precisely when
the first plus run of its leading exponent reaches n. -/
theorem run_iff (px : 0 < x) (h : Index x e) :
    omega0 ^ n ≤ alpha x ↔ n ≤ alpha e := by
  constructor
  · intro l
    by_contra! small
    let p := alpha e
    have de : Dom x (ι (omega0 ^ p)) := by
      rw [← omega_ordinal]
      refine h.1.trans (posDom (om_pos _).le ?_)
      exact power_le.mp (by rw [(onto e).choose_spec,(onto (ι p)).choose_spec]; exact major e)
    obtain ⟨k,hk⟩ := de
    rw [abs_of_pos px,abs_of_pos (ppos _),mul_comm,← cast,← emb_mul] at hk
    have le := toSurreal.monotone (l.trans (least hk))
    rw [emb_mul,cast,mul_comm,← omega_ordinal,← omega_ordinal] at le
    apply step (toSurreal.strictMono small)
    exact ⟨k,by rwa [abs_of_pos (om_pos _),abs_of_pos (om_pos _)]⟩
  · intro l
    by_contra! small
    have pos : 0 < alpha x := toSurreal.lt_iff_lt.mp (by
      rw [emb_zero]; exact px.trans_le (major x))
    obtain ⟨p,pn,d⟩ := cofinal pos small
    have pe : ι p < e := lt_of_not_ge fun t => (pn.trans_le l).not_le (least t)
    rw [← omega_ordinal] at d
    exact step pe (h.2.trans ((posDom px.le (major x)).trans d))

/-- Distinct leaders. The upper bound on a includes coefficient one
and a negative tail. It also forces the comparison with b via the leaders. -/
theorem different (pa : 0 < a) (pb : 0 < b)
    (ha : Index a (ι n)) (hb : Index b e) (ne : e ≠ ι n) :
    Red b a ↔ MinusAfter n e ∧ a < ι (omega0 ^ n) := by
  rw [minus_iff, cell_test]
  constructor
  · rintro ⟨ba,ac⟩
    have l : e < ι n := lt_of_le_of_ne (le_of_not_gt fun g =>
      ba.asymm (cmp pb ha hb g)) ne
    have up := least (cmp (ppos n) hb (ordinal_index n) l).le
    have al : omega0 ^ n ≤ alpha a := (run_iff pa ha).mpr (fixed n).ge
    exact ⟨⟨(least l.le).antisymm ((run_iff pb hb).mp (al.trans (least ac.le))),l⟩,
      ac.trans_le (toSurreal.monotone up)⟩
  · rintro ⟨⟨eq,l⟩,ac⟩
    exact ⟨cmp pa hb ha l, ac.trans_le (toSurreal.monotone ((run_iff pb hb).mpr eq.ge))⟩

theorem passing (pa : 0 < a) (pb : 0 < b) (ha : Index a (ι n)) (hb : Index b e) :
    Red b a ↔ (MinusAfter n e ∧ a < ι (omega0 ^ n)) ∨
      (e = ι n ∧ b < a ∧ a < ι (alpha b)) := by
  by_cases eq : e = ι n
  · have no : ¬ MinusAfter n e := fun t => ((minus_iff.mp t).2.ne eq)
    rw [cell_test, and_iff_right eq, or_iff_right (fun h => no h.1)]
  · simp only [eq,false_and,or_false,different pa pb ha hb eq]

end Dissertation.Passing
