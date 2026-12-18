import SurrealAnalysis.Limits.P2CuestaIVT

/-! §2.4.3. Transport of the infinity gap into every open interval.
This gives total disconnectedness for unrestricted order opens. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B025 Dissertation.CutReview Dissertation.B045 Dissertation.SurdReview
variable {X : Set Surreal.{u}} {a b s t x y : Surreal.{u}}

def transport (a b t : Surreal.{u}) := a + (b-a) * t / (1+t)

theorem transport_lower (l : a < b) (h : 0 < t) : a < transport a b t :=
  lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr l) h) (add_pos zero_lt_one h))

theorem transport_upper (l : a < b) (h : 0 < t) : transport a b t < b := by
  rw [transport,← lt_sub_iff_add_lt',div_lt_iff₀ (add_pos zero_lt_one h)]
  exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr l)

theorem transport_strict (l : a < b) (h : 0 < s) (g : s < t) :
    transport a b s < transport a b t := by
  rw [transport,transport,add_lt_add_iff_left,
    div_lt_iff₀ (add_pos zero_lt_one h), div_mul_eq_mul_div, lt_div_iff₀ (add_pos zero_lt_one (h.trans g)),
    mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr l)

theorem transport_surjective (l : a < x) (r : x < b) :
    ∃ t > 0, transport a b t = x := by
  let t := (x-a)/(b-x)
  have p : 0 < t := div_pos (sub_pos.mpr l) (sub_pos.mpr r)
  have m : t * (b-x) = x-a := div_mul_cancel₀ _ (sub_pos.mpr r).ne'
  refine ⟨t,p,?_⟩
  rw [transport,add_comm,← eq_sub_iff_add_eq,div_eq_iff (add_pos zero_lt_one p).ne']
  linarith

def lowerImage (a b : Surreal.{u}) : Set Surreal.{u} :=
  {x | ∃ n : ℕ, x < transport a b (n+1)}

theorem transported_sides (l : a < b) (h : 0 < t) :
    transport a b t ∈ lowerImage a b ↔ t ∈ infinityCut.L := by
  constructor
  · rintro ⟨n,v⟩
    refine ⟨n+1,?_⟩
    rw [Nat.cast_succ]
    exact le_of_not_gt fun k =>
      v.asymm (transport_strict l (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) k)
  · rintro ⟨n,v⟩
    exact ⟨n,transport_strict l h (v.trans_lt (lt_add_one _))⟩

theorem transported_upper (l : a < b) (h : 0 < t) :
    transport a b t ∈ (lowerImage a b)ᶜ ↔ t ∈ infinityCut.R := by
  rw [Set.mem_compl_iff,transported_sides l h]
  exact ⟨fun p => (infinity_gap.2.1 _).resolve_left p,
    fun p q => (infinity_gap.1 _ q _ p).false⟩

theorem transported_open (l : a < b) :
    LocalOpen (lowerImage a b) ∧ LocalOpen (lowerImage a b)ᶜ := by
  constructor
  · rintro x ⟨n,k⟩
    exact ⟨x-1,_,sub_lt_self _ zero_lt_one,k,fun y hy => ⟨n,hy.2⟩⟩
  · intro x h
    have p (n : ℕ) : transport a b (n+1) < x := by
      have q : transport a b (((n+1:ℕ):Surreal.{u})+1) ≤ x :=
        le_of_not_gt fun r => h ⟨n+1,r⟩
      rw [Nat.cast_succ] at q
      exact (transport_strict l (by positivity) (lt_add_one _)).trans_le q
    obtain ⟨z,u,v⟩ := interpolate (fun n : ULift.{u} ℕ => transport a b (n.down+1))
      (fun _ : PUnit.{u+1} => x) (fun n _ => p n.down)
    refine ⟨z,x+1,v PUnit.unit,lt_add_one _,?_⟩
    rintro y hy ⟨n,k⟩
    exact k.asymm ((u ⟨n⟩).trans hy.1)

theorem transported_gap (l : a < b) :
    OrdinaryGap ⟨lowerImage a b,(lowerImage a b)ᶜ⟩ ∧ a ∈ lowerImage a b ∧ b ∉ lowerImage a b := by
  have ha : a ∈ lowerImage a b := ⟨0,transport_lower l (by simp)⟩
  have hb : b ∉ lowerImage a b := by
    rintro ⟨n,k⟩
    exact k.asymm (transport_upper l (by positivity))
  refine ⟨⟨?_,fun t => Classical.em (t ∈ lowerImage a b),⟨a,ha⟩,⟨b,hb⟩,?_,?_⟩,ha,hb⟩
  · rintro x ⟨n,k⟩ y h
    exact lt_of_not_ge fun v => h ⟨n,v.trans_lt k⟩
  · rintro ⟨x,h,g⟩
    obtain ⟨s,t,p,q,u⟩ := (transported_open l).1 x h
    obtain ⟨y,m,n⟩ := dense q
    exact m.not_le (g (u ⟨p.trans m,n⟩))
  · rintro ⟨x,h,g⟩
    obtain ⟨s,t,p,q,u⟩ := (transported_open l).2 x h
    obtain ⟨y,m,n⟩ := dense p
    exact n.not_le (g (u ⟨m,n.trans q⟩))

theorem totally_disconnected (h : Connected LocalOpen X) : X.Subsingleton := by
  have impossible (a b) (ha : a ∈ X) (hb : b ∈ X) (l : a < b) : False := by
    obtain ⟨u,v⟩ := transported_open l
    obtain ⟨_,p,q⟩ := transported_gap l
    exact h _ _ u v (fun x _ => by simp) _ ha _ hb p q
  intro a ha b hb
  rcases lt_trichotomy a b with l|l|l
  · exact (impossible a b ha hb l).elim
  · exact l
  · exact (impossible b a hb ha l).elim

end Dissertation.Phase2.Cuesta
