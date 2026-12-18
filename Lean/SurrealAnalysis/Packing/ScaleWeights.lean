import SurrealAnalysis.Packing.Routes
/-! Product inequality for the weights of lower prefixes. Upper ancestors
of a product factor through upper ancestors of its two inputs. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y z : Surreal.{u}} {d e f : Scale.{u}} {c i j P : O.{u}} {p : Days.{u}}

theorem advance (ij : i ≤ j) (_jc : j ≤ c) :
    (part c p).before i + mass c (fun k => p k ∧ i ≤ k ∧ k < j) ≤ (part c p).before j := by
  let q := fun k => p k ∧ i ≤ k ∧ k < j
  have mono : Monotone (part c p).before := by
    intro a b l
    rcases l.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (part c p).mono a b lt
  have bd : mass c q ≤ (part c p).before j - (part c p).before i := by
    apply ranked (f := fun k => (part c p).before k - (part c p).before i)
    · intro k hk h
      apply (add_lt_add_iff_left ((part c p).before i)).mp
      rw [Ordinal.add_sub_cancel_of_le (mono h.2.1),
        Ordinal.add_sub_cancel_of_le (mono ij)]
      exact (part c p).step _ _ ⟨hk,h.1⟩ h.2.2
    intro k l kl lc hk hl
    apply (add_lt_add_iff_left ((part c p).before i)).mp
    rw [Ordinal.add_sub_cancel_of_le (mono hk.2.1),Ordinal.add_sub_cancel_of_le (mono hl.2.1)]
    exact (part c p).step _ _ ⟨kl.trans lc,hk.1⟩ kl
  exact (add_le_add_left bd _).trans_eq (Ordinal.add_sub_cancel_of_le (mono ij))

theorem growsWeight {d : Scale} {f : ℕ → O} (ord : Monotone f) (bd : ∀ n, f n ≤ c)
    (h : ∀ n, W d ≤ weight c (fun k => p k ∧ f n ≤ k ∧ k < f (n+1))) :
    W d < weight c p := by
  have step (n : ℕ) : W d * n ≤ (part c p).before (f n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      exact (add_le_add ih ((h n).trans (leading_le_self _))).trans
        (advance (ord (Nat.le_succ n)) (bd _))
  by_contra! l
  have r : mass c p < W d * omega0 := by
    have u : W d = omega0 ^ log omega0 (mass (length d.val) (low d)) := by
      unfold W weight leading
      rw [if_neg (fun t => (wpos d).ne' ((leading_zero _).mpr t))]
    rw [u,← opow_succ]
    apply small _ (principal_natural _)
    exact l.trans_lt (u.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ _)))
  obtain ⟨n,hn,lt⟩ := (lt_mul_of_limit isLimit_omega0).mp r
  obtain ⟨k,rfl⟩ := lt_omega0.mp hn
  exact lt.not_le ((step k).trans ((part c p).bound _))

theorem cofinalBound (pr : Principal (· ♯ ·) P)
    (h : ∀ i < c, p i → ∃ q : Days, (∀ j < i, p j → q j) ∧ weight c q < P) :
    mass c p ≤ P := by
  by_contra! l
  obtain ⟨i,hi,e⟩ := (part c p).full _ l
  obtain ⟨q,t,u⟩ := h i hi.1 hi.2
  exact (small u pr).not_le (e.ge.trans (restrict_before hi.1 hi.2 t))

theorem wStrict (h : d.val ≼ e.val) (l : d.val < e.val) : W d < W e := by
  let f := fun n : ℕ => length (n*d.val)
  have inc : Monotone f := monotone_nat_of_le_succ fun n => (increment d n).1
  have pf (n : ℕ) : (n*d.val) ≼ e.val := nat_prefix h e.pos (smaller l) n
  have lt (n : ℕ) : n*d.val < e.val := tinyLower (shorter h l.ne) l n
  apply growsWeight inc (fun n => (pf n).1)
  intro n
  let a := (n:Surreal.{u})*d.val
  let b := ((n+1:ℕ):Surreal.{u})*d.val
  have q : b-a = d.val := by simp [a,b,Nat.cast_succ,add_mul]
  have r : Dom d.val (b-a) := by rw [q]; exact Dom.refl _
  have s : Dom (b-a) d.val := by rw [q]; exact Dom.refl _
  by_cases hn : n = 0
  · subst n
    apply wmono
    rintro i hi ⟨t,u,rfl⟩
    exact ⟨hi.trans (shorter h l.ne),⟨t,⟨chain_prefix u.1 h,u.2.trans l⟩,rfl⟩,by
      simp [f,length_zero,hi]⟩
  refine (slotCost (increment d n) r s (pf (n+1)).1).trans (wmono ?_)
  intro i hi w
  obtain ⟨t,et,tp⟩ := day _ w.2.le
  have z : Solid a b := by
    cases n with
    | zero => contradiction
    | succ n => exact whole d n
  have u := (z.2.2 _ (common_prefix z.1 tp (w.1.trans_eq et.symm)) tp).1
    (sub_pos.mp (d.pos.trans_eq q.symm))
  exact ⟨hi,⟨t,⟨chain_prefix tp (pf _),u.trans_lt (lt _)⟩,et⟩,w⟩

theorem lowBound (h : d.val ≼ e.val) (l : d.val < e.val) (n : ℕ) :
    weight (length e.val) (fun i => low e i ∧ i < length ((n+1:ℕ)*d.val)) ≤ W d := by
  refine (wmerge (q := low d) (r := span d.val ((n+1:ℕ)*d.val)) ?_).trans
    (max_le (wmono ?_) ((gridWhole d n).2 _))
  · rintro i _ ⟨⟨t,s,et⟩,lt⟩
    rcases lt_or_ge i (length d.val) with a|a
    · exact .inl ⟨t,⟨common_prefix s.1 h (et.trans_lt a).le,
        (lowerDay s.1 h s.2 l).mp (et.trans_lt a)⟩,et⟩
    exact .inr ⟨a,lt⟩
  rintro i _ ⟨t,s,rfl⟩
  exact ⟨shorter s.1 s.2.ne,t,s,rfl⟩

theorem wProduct (e f : Scale.{u}) : W (scaleProduct e f) ≤ W e ⨳ W f := by
  generalize hm : length e.val ♯ length f.val = m
  induction m using Ordinal.induction generalizing e f with
  | h m ih =>
    let D := scaleProduct e f
    have P : Principal (· ♯ ·) (W e ⨳ W f) := principal_product (head_principal _) (head_principal _)
    have bound (d : Scale) (p : d.val ≼ D.val) (l : d.val < D.val) :
        W d < W e ⨳ W f := by
      have side (a b : Scale.{u}) (eq : a.val*b.val = D.val)
          (sz : length a.val ♯ length b.val = m) (h : lower a b d) :
          W d < W a ⨳ W b := by
        obtain ⟨g,lt,r,s⟩ := h
        obtain ⟨j,v⟩ := interval_scale r.le
        have jl := (v.2.2 _ le_rfl r.le).trans_lt lt
        have ja := v.2.1.lt_of_ne fun q => jl.ne (congrArg length q)
        have jp : j.val ≼ a.val := min_prefix (.inl ⟨le_rfl,ja.le,fun _ u w =>
          v.2.2 _ (v.1.trans u) w⟩)
        have k : d.val ≤ (scaleProduct j b).val := s.trans (mul_le_mul_of_nonneg_right v.1 b.pos.le)
        have t : (scaleProduct j b).val ≤ D.val := (mul_le_mul_of_nonneg_right ja.le b.pos.le).trans_eq eq
        have q : W d ≤ W (scaleProduct j b) := by
          rcases k.eq_or_lt with eq'|u
          · rw [ext_val eq']
          exact (wStrict (min_prefix (.inl ⟨le_rfl,k,fun _ s r =>
            (min_left p l.le).2.2 _ s (r.trans t)⟩)) u).le
        exact (q.trans (ih _ ((nadd_lt_nadd_right jl _).trans_eq sz) j b rfl)).trans_lt
          (nmul_lt_nmul_of_pos_right (wStrict jp ja) (wpos b))
      rcases lower_cut (d := d) (e := e) (f := f) l (min_left p l.le) with h|h
      · exact side e f rfl hm h
      rw [nmul_comm]
      exact side f e (mul_comm _ _) ((nadd_comm _ _).trans hm) h
    apply (leading_le_self _).trans
    apply cofinalBound P
    rintro _ _ ⟨t,u,rfl⟩
    rcases u.nn.eq_or_lt with h|h
    · rw [← h,length_zero]
      exact ⟨fun _ => False,fun i hi => (hi.not_le (Ordinal.zero_le i)).elim,
        (nullmass _ _ (fun _ _ => id)).trans_lt (by
          have v := nmul_lt_nmul_of_pos_right (wpos e) (wpos f)
          rwa [zero_nmul] at v)⟩
    obtain ⟨d,a,b⟩ := exists_scale h.ne'
    have dp := d.simplest h a b
    have l : d.val < D.val := lt_of_not_ge fun w =>
      u.tiny ((posDom D.pos.le w).trans b)
    have pr := chain_prefix dp u.1
    obtain ⟨n,hn⟩ := a
    rw [abs_of_pos h,abs_of_pos d.pos] at hn
    have lt : t < ((n+1:ℕ):Surreal.{u})*d.val := by rw [Nat.cast_succ,add_mul,one_mul]; linarith [d.pos]
    have ll := (lowerDay u.1 (nat_prefix pr D.pos (smaller l) (n+1)) u.2
      (tinyLower (shorter pr l.ne) l (n+1))).mpr lt
    exact ⟨_,fun _ k s => ⟨s,k.trans ll⟩,(lowBound pr l n).trans_lt (bound d pr l)⟩

def Up (e d : Scale) := d.val ≼ e.val ∧ e.val ≤ d.val

theorem factorUp (e f d : Scale.{u}) (hd : Up (scaleProduct e f) d) :
    ∃ a b, Up e a ∧ Up f b ∧ a.val*b.val = d.val := by
  generalize hm : length e.val ♯ length f.val = m
  induction m using Ordinal.induction generalizing e f with
  | h m ih =>
    rcases hd.2.eq_or_lt with eq|l
    · exact ⟨e,f,⟨reflP _,le_rfl⟩,⟨reflP _,le_rfl⟩,eq⟩
    have side (u v : Scale.{u}) (eq : u.val*v.val = (scaleProduct e f).val)
        (sz : length u.val ♯ length v.val = m) (h : upper u v d) :
        ∃ a b, Up u a ∧ Up v b ∧ a.val*b.val = d.val := by
      obtain ⟨g,lt,r,s⟩ := h
      obtain ⟨j,t⟩ := interval_scale r.le
      have jl := (t.2.2 _ r.le le_rfl).trans_lt lt
      have jp : j.val ≼ u.val := min_prefix (.inr ⟨t.1,le_rfl,fun _ a b =>
        t.2.2 _ a (b.trans t.2.1)⟩)
      have low' : (scaleProduct e f).val ≤ (scaleProduct j v).val :=
        eq.ge.trans (mul_le_mul_of_nonneg_right t.1 v.pos.le)
      have high : (scaleProduct j v).val ≤ d.val :=
        (mul_le_mul_of_nonneg_right t.2.1 v.pos.le).trans s
      obtain ⟨a,b,⟨pa,la⟩,pb,g⟩ := ih _ ((nadd_lt_nadd_right jl _).trans_eq sz) j v
        ⟨min_prefix (.inr ⟨high,le_rfl,fun _ u w =>
          (min_right hd.1 hd.2).2.2 _ (low'.trans u) w⟩),high⟩ rfl
      exact ⟨a,b,⟨chain_prefix pa jp,t.1.trans la⟩,pb,g⟩
    rcases upper_cut (d := d) (e := e) (f := f) l (min_right hd.1 hd.2) with h|h
    · exact side e f rfl hm h
    obtain ⟨a,b,p,q,r⟩ := side f e (mul_comm _ _) ((nadd_comm _ _).trans hm) h
    exact ⟨b,a,q,p,(mul_comm _ _).trans r⟩

end Dissertation.B052
