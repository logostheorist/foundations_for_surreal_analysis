import SurrealAnalysis.Limits.P2CuestaLimitLaws
import SurrealAnalysis.Tameness.Endpoints

/-! §2.4.3. One-sided and two-sided limit presentations. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview Dissertation.Limits
variable {f g : Surreal.{u} → Surreal.{u}} {a b c d e l : Surreal.{u}}

abbrev TailTest := (Surreal.{u} → Prop) → Prop

def leftTest (b a : Surreal.{u}) : TailTest.{u} :=
  fun P => ∃ t, b < t ∧ t < a ∧ ∀ x, t ≤ x → x < a → P x

def rightTest (a c : Surreal.{u}) : TailTest.{u} :=
  fun P => ∃ t, a < t ∧ t < c ∧ ∀ x, a < x → x ≤ t → P x

structure TailProperties (T : TailTest.{u}) : Prop where
  mono {P Q : Surreal.{u} → Prop} : T P → (∀ x, P x → Q x) → T Q
  meet {P Q : Surreal.{u} → Prop} : T P → T Q → ∃ x, P x ∧ Q x

theorem left_properties (b a : Surreal.{u}) : TailProperties (leftTest b a) := by
  constructor
  · rintro _ _ ⟨t,p,q,h⟩ k
    exact ⟨t,p,q,fun x l r => k x (h x l r)⟩
  · rintro _ _ ⟨s,_,p,h⟩ ⟨t,_,q,k⟩
    exact ⟨max s t,h _ (le_max_left _ _) (max_lt p q),k _ (le_max_right _ _) (max_lt p q)⟩

theorem right_properties (a c : Surreal.{u}) : TailProperties (rightTest a c) := by
  constructor
  · rintro _ _ ⟨t,p,q,h⟩ k
    exact ⟨t,p,q,fun x l r => k x (h x l r)⟩
  · rintro _ _ ⟨s,p,_,h⟩ ⟨t,q,_,k⟩
    exact ⟨min s t,h _ (lt_min p q) (min_le_left _ _),k _ (lt_min p q) (min_le_right _ _)⟩

def lowerClass (T : TailTest.{u}) (f : Surreal.{u} → Surreal.{u}) :=
  {p | T (fun x => p < f x)}

def upperClass (T : TailTest.{u}) (f : Surreal.{u} → Surreal.{u}) :=
  {q | T (fun x => f x < q)}

def tailPair (T : TailTest.{u}) (f : Surreal.{u} → Surreal.{u}) : Sides.{u} :=
  ⟨{p | ∃ m, p < m ∧ m ∈ lowerClass T f}, {q | ∃ s, s < q ∧ s ∈ upperClass T f}⟩

def reads (A : Sides.{u}) (v : Result.{u}) :=
  ∃ h : Separated A, A = analyticSides A h ∧ analytic (N A h) = v

theorem reads_num (A : Sides.{u}) : reads A (.num l) ↔ A = strict l := by
  constructor
  · rintro ⟨s,t,k⟩
    unfold analyticSides at t
    rwa [k] at t
  · rintro rfl
    let s := separated (strict_value l).1
    have p := (num_iff s).mpr (strict_value l)
    refine ⟨s,?_,?_⟩
    · rw [analyticSides,p]
      rfl
    · rw [p]
      rfl

variable {T U : TailTest.{u}}

theorem one_sided (T : TailTest.{u}) :
    reads (tailPair T f) (.num l) ↔
      IsLUB (lowerClass T f) l ∧ IsGLB (upperClass T f) l := by
  rw [reads_num,Endpoints.endpoint,Endpoints.inf_endpoint]
  constructor
  · intro h
    constructor
    · intro p
      change (∃ m ∈ lowerClass T f, p < m) ↔ p < l
      rw [show (p < l) = (p ∈ (strict l).L) from rfl,← h]
      exact exists_congr fun _ => and_comm
    · intro p
      rw [show (l < p) = (p ∈ (strict l).R) from rfl,← h]
      exact exists_congr fun _ => and_comm
  · rintro ⟨k,v⟩
    exact sides_ext (fun p => (exists_congr fun _ => and_comm).trans (k p))
      (fun p => (exists_congr fun _ => and_comm).trans (v p))

theorem intersect_pair (h : TailProperties T) (k : TailProperties U) (f : Surreal.{u} → Surreal.{u}) :
    tailPair (fun P => T P ∧ U P) f =
      ⟨(tailPair T f).L ∩ (tailPair U f).L,(tailPair T f).R ∩ (tailPair U f).R⟩ := by
  apply sides_ext
  · intro p
    constructor
    · rintro ⟨m,w,r,s⟩
      exact ⟨⟨m,w,r⟩,⟨m,w,s⟩⟩
    · rintro ⟨⟨m,u,r⟩,⟨n,v,s⟩⟩
      exact ⟨min m n,lt_min u v,h.mono r (fun _ b => (min_le_left _ _).trans_lt b),
          k.mono s (fun _ b => (min_le_right _ _).trans_lt b)⟩
  · intro p
    constructor
    · rintro ⟨m,w,r,s⟩
      exact ⟨⟨m,w,r⟩,⟨m,w,s⟩⟩
    · rintro ⟨⟨m,u,r⟩,⟨n,v,s⟩⟩
      exact ⟨max m n,max_lt u v,h.mono r (fun _ b => b.trans_le (le_max_left _ _)),
          k.mono s (fun _ b => b.trans_le (le_max_right _ _))⟩

theorem strict_forced (h : TailProperties T)
    (p : (strict l).L ⊆ (tailPair T f).L) (q : (strict l).R ⊆ (tailPair T f).R) :
    tailPair T f = strict l := by
  apply sides_ext
  · intro x
    refine ⟨?_,fun h => p h⟩
    rintro ⟨m,t,r⟩
    change x < l
    by_contra! bad
    obtain ⟨s,w,g⟩ := q (show m ∈ (strict l).R from bad.trans_lt t)
    obtain ⟨z,u,v⟩ := h.meet r g
    exact w.asymm (u.trans v)
  · intro x
    refine ⟨?_,fun h => q h⟩
    rintro ⟨m,t,r⟩
    change l < x
    by_contra! bad
    obtain ⟨s,w,g⟩ := p (show m ∈ (strict l).L from t.trans_le bad)
    obtain ⟨z,u,v⟩ := h.meet g r
    exact w.asymm (u.trans v)

theorem left_right_agree (ba : b < a) (ac : a < c) :
    Numeric f a l ↔ reads (tailPair (leftTest b a) f) (.num l) ∧
      reads (tailPair (rightTest a c) f) (.num l) := by
  rw [numeric_iff_strict,reads_num,reads_num,← interval_pair ba ac]
  change tailPair (fun P => leftTest b a P ∧ rightTest a c P) f = _ ↔ _
  rw [intersect_pair (left_properties b a) (right_properties a c)]
  constructor
  · intro h
    exact ⟨strict_forced (left_properties b a) (by rw [← h]; exact Set.inter_subset_left)
      (by rw [← h]; exact Set.inter_subset_left),
      strict_forced (right_properties a c) (by rw [← h]; exact Set.inter_subset_right)
      (by rw [← h]; exact Set.inter_subset_right)⟩
  · rintro ⟨h,g⟩
    rw [h,g,Set.inter_self,Set.inter_self]

theorem pair_restriction (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (germ : ∀ x, b < x → x < d → x ≠ c → f x = g x) :
    intervalPair f a c e = intervalPair g b c d := by
  rw [interval_pair (ab.trans bc) (cd.trans de),interval_pair bc cd]
  have aux (P : Surreal.{u} → Prop) : EventuallyAt c (fun x => P (f x)) ↔
      EventuallyAt c (fun x => P (g x)) := by
    rw [← tails_iff bc cd,← tails_iff bc cd]
    have v (u v : Surreal.{u} → Surreal.{u}) (h : ∀ x, b < x → x < d → x ≠ c → u x = v x) :
        Tails b c d (fun x => P (u x)) → Tails b c d (fun x => P (v x)) := by
      rintro ⟨⟨s,l,m,r⟩,⟨t,p,q,k⟩⟩
      refine ⟨⟨s,l,m,fun x w z => ?_⟩,⟨t,p,q,fun x w z => ?_⟩⟩
      · change P (v x)
        rw [← h x (l.trans_le w) (z.trans cd) z.ne]; exact r _ w z
      · change P (v x)
        rw [← h x (bc.trans w) (z.trans_lt q) w.ne']; exact k _ w z
    exact ⟨v f g germ,v g f (fun x p q k => (germ x p q k).symm)⟩
  apply sides_ext
  · intro p
    exact exists_congr fun m => and_congr_right fun _ => aux (fun v => m < v)
  · intro p
    exact exists_congr fun m => and_congr_right fun _ => aux (fun v => v < m)

end Dissertation.Phase2.Cuesta
