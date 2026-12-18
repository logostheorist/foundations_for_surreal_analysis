import SurrealAnalysis.Prefixes.ProductLimits
/-! Count selected sign days by their inherited order. Each group can be
charged to a rectangle. Rectangles are ordered by disjoint projections
in at least one coordinate. Only leading powers are compared locally. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local notation:50 x " ≼ " y => Word.Prefix (word x) (word y)

abbrev O := Ordinal.{u}
abbrev Days := O.{u} → Prop
def mass (c : O) (p : Days) := (part c p).size
def weight (c : O) (p : Days) := leading (mass c p)

variable {a b c : O.{u}} {p q r : Days.{u}}

theorem ranked {f : O → O} (bd : ∀ i < c, p i → f i < b)
    (inc : ∀ i j, i < j → j < c → p i → p j → f i < f j) :
    mass c p ≤ b := by
  have step : ∀ s, ∀ i, i < c → p i → (part c p).before i = s → s ≤ f i := by
    intro s
    induction s using Ordinal.induction with
    | h s ih =>
      intro i hi pi eq
      by_contra! lt
      obtain ⟨j,hj,e⟩ := (part c p).full _ (lt.trans_le
        (eq.ge.trans ((part c p).bound _)))
      have l := (part c p).ordered _ hj _ ⟨hi,pi⟩ (e.trans_lt (lt.trans_eq eq.symm))
      exact (inc _ _ l hi hj.2 pi).not_le (ih _ lt _ hj.1 hj.2 e)
  by_contra! h
  obtain ⟨i,hi,e⟩ := (part c p).full _ h
  exact (bd _ hi.1 hi.2).not_le (step _ _ hi.1 hi.2 e)

theorem embed (F : O → O → Prop)
    (ex : ∀ i < c, p i → ∃ j < b, q j ∧ F i j)
    (inc : ∀ i j k l, i < k → F i j → F k l → j < l) :
    mass c p ≤ mass b q := by
  classical
  have w : ∀ i, ∃ j, i < c → p i → j < b ∧ q j ∧ F i j := by
    intro i
    by_cases t : i < c ∧ p i
    · obtain ⟨j,h⟩ := ex _ t.1 t.2
      exact ⟨j,fun _ _ => h⟩
    exact ⟨0,fun l h => (t ⟨l,h⟩).elim⟩
  choose f hf using w
  apply ranked (f := fun i => (part b q).before (f i))
  · intro i l t
    exact (part b q).inside _ ⟨(hf i l t).1,(hf i l t).2.1⟩
  intro i k h l pi pk
  obtain ⟨u,v,s⟩ := hf i (h.trans l) pi
  exact (part b q).step _ _ ⟨u,v⟩ (inc _ _ _ _ h s (hf k l pk).2.2)

theorem mass_mono (h : ∀ i < c, p i → i < b ∧ q i) : mass c p ≤ mass b q := by
  apply embed (fun i j => i = j)
  · exact fun i l v => ⟨i,(h _ l v).1,(h _ l v).2,rfl⟩
  rintro i _ k _ l rfl rfl
  exact l

theorem mass_bd (c : O) (p : Days) : mass c p ≤ c :=
  ranked (f := id) (fun _ h _ => h) (fun _ _ h _ _ _ => h)

theorem mass_all (c : O) : mass c (fun _ => True) = c := by
  refine (mass_bd _ _).antisymm ?_
  have h : ∀ i ≤ c, i ≤ (part c (fun _ => True)).before i := by
    intro i
    induction i using Ordinal.induction with
    | h i ih =>
      intro hi
      by_contra! l
      exact ((part c (fun _ => True)).step _ _ ⟨l.trans_le hi,trivial⟩ l).not_le
        (ih _ l (l.le.trans hi))
  exact (h _ le_rfl).trans ((part c _).bound _)

theorem wmono (h : ∀ i < c, p i → i < b ∧ q i) : weight c p ≤ weight b q :=
  leading_mono (mass_mono h)

theorem wmerge (h : ∀ i < c, p i → q i ∨ r i) :
    weight c p ≤ max (weight c q) (weight c r) := by
  have t := (part c q).merge (part c r) (part c p) (by
    intro i hi
    exact (h i hi.1 hi.2).imp (fun v => ⟨hi.1,v⟩) (fun v => ⟨hi.1,v⟩))
  apply (leading_mono t).trans
  change leading (mass c q ♯ mass c r) ≤ _
  by_contra! l
  have aux {x y : O.{u}} (h : leading x < leading y) : x < leading y := by
    obtain ⟨n,hn⟩ := head_multiple x
    exact hn.trans_lt (finite_repeat h (head_principal _) n)
  exact ((head_principal _) (aux (max_lt_iff.mp l).1) (aux (max_lt_iff.mp l).2)).not_le
    (leading_le_self _)

theorem small {x y : O.{u}} (h : leading x < y) (p : Principal (· ♯ ·) y) : x < y := by
  obtain ⟨n,hn⟩ := head_multiple x
  exact hn.trans_lt (finite_repeat h p n)

abbrev Row := Scale.{u} → Days.{u}
def Sorted (c : O) (Z : Row) := ∀ {e d : Scale} {i j}, d.val < e.val →
    i < c → j < c → Z e i → Z d j → i < j

def cost (c : O) (Z : Row) (S : Set Scale) :=
  weight c (fun i => ∃ e ∈ S, Z e i)

theorem combine {Z : Row} {S T U : Set Scale}
    (h : ∀ d ∈ S, d ∈ T ∨ d ∈ U) :
    cost c Z S ≤ max (cost c Z T) (cost c Z U) := by
  apply wmerge
  rintro i _ ⟨e,s,k⟩
  exact (h e s).imp (fun v => ⟨e,v,k⟩) (fun v => ⟨e,v,k⟩)

def Paid (a b c : O) (X Y Z : Row) (d : Scale) :=
  ∃ e f : Scale, e.val*f.val = d.val ∧
    weight c (Z d) ≤ weight a (X e) ⨳ weight b (Y f)

theorem paySwap {X Y Z : Row} {d : Scale} (h : Paid a b c X Y Z d) : Paid b a c Y X Z d := by
  obtain ⟨e,f,r,w⟩ := h
  exact ⟨f,e,(mul_comm _ _).trans r, w.trans_eq (nmul_comm _ _)⟩

def Bill (a b c : O) (X Y Z : Row) (S : Set Scale) :=
  Sorted a X → Sorted b Y → Sorted c Z → (∀ d ∈ S, Paid a b c X Y Z d) →
    cost c Z S ≤ leading a ⨳ leading b

def Works (a b : O) := ∀ {c : O} {X Y Z : Row} {S : Set Scale}, Bill a b c X Y Z S

theorem swap {a b : O} (h : Works a b) : Works b a := by
  intro c X Y Z S x y z p
  rw [nmul_comm]
  exact h y x z (fun d hd => paySwap (p d hd))


theorem bisectBill {l r b : O.{u}} (lh : Works l b) (rh : Works r b) : Works (l+r) b := by
  intro c X Y Z S x y z p
  let X' : Row := fun e i => X e (l+i)
  have dx : Sorted l X := fun h u v => x h (u.trans_le (le_add_right _ _)) (v.trans_le (le_add_right _ _))
  have ex : Sorted r X' := fun h u v s t => (add_lt_add_iff_left l).mp
    (x h (add_lt_add_left u l) (add_lt_add_left v l) s t)
  let T := {d | d ∈ S ∧ Paid l b c X Y Z d}
  let U := {d | d ∈ S ∧ Paid r b c X' Y Z d}
  have cov : ∀ d ∈ S, d ∈ T ∨ d ∈ U := by
    intro d hd
    obtain ⟨e,f,g,w⟩ := p d hd
    have cut : weight (l+r) (X e) ≤ max (weight l (X e)) (weight r (X' e)) := by
      let Q : Days := fun i => X e i ∧ i < l
      let R : Days := fun i => X e i ∧ l ≤ i
      refine (wmerge (q := Q) (r := R) (fun i _ t =>
        (lt_or_ge i l).imp (fun u => ⟨t,u⟩) (fun u => ⟨t,u⟩))).trans (max_le_max
          (wmono (fun _ _ t => ⟨t.2,t.1⟩)) (leading_mono ?_))
      apply embed (fun i j => l+j = i)
      · intro i hi h
        exact ⟨i-l,(sub_lt_of_le h.2).mpr hi, by
          unfold X'
          rw [Ordinal.add_sub_cancel_of_le h.2]
          exact h.1,Ordinal.add_sub_cancel_of_le h.2⟩
      rintro _ j _ k h rfl rfl
      exact (add_lt_add_iff_left l).mp h
    rcases le_max_iff.mp cut with h|h
    · exact .inl ⟨hd,e,f,g,w.trans (nmul_le_nmul_right h _)⟩
    · exact .inr ⟨hd,e,f,g,w.trans (nmul_le_nmul_right h _)⟩
  exact (combine cov).trans (max_le
    ((lh dx y z (fun _ h => h.2)).trans (nmul_le_nmul_right (leading_mono (le_add_right _ _)) _))
    ((rh ex y z (fun _ h => h.2)).trans (nmul_le_nmul_right (leading_mono (le_add_left _ _)) _)))

theorem paid_pos {X Y Z : Row} {e f d : Scale} {i : O} (hi : i < c) (t : Z d i)
    (w : weight c (Z d) ≤ weight a (X e) ⨳ weight b (Y f)) :
    (∃ j < a, X e j) ∧ (∃ k < b, Y f k) := by
  have h : weight c (Z d) ≠ 0 := fun r =>
    ((part c (Z d)).inside _ ⟨hi,t⟩).not_le (((leading_zero _).mp r).le.trans (Ordinal.zero_le _))
  constructor
  · by_contra! l
    have u : mass a (X e) = 0 := by
      apply le_antisymm _ (Ordinal.zero_le _)
      by_contra! v
      obtain ⟨j,hj,_⟩ := (part a (X e)).full _ v
      exact l j hj.1 hj.2
    rw [show weight a (X e) = 0 from (leading_zero _).mpr u,zero_nmul] at w
    exact h (w.antisymm (Ordinal.zero_le _))
  · by_contra! l
    have u : mass b (Y f) = 0 := by
      apply le_antisymm _ (Ordinal.zero_le _)
      by_contra! v
      obtain ⟨j,hj,_⟩ := (part b (Y f)).full _ v
      exact l j hj.1 hj.2
    rw [show weight b (Y f) = 0 from (leading_zero _).mpr u,nmul_zero] at w
    exact h (w.antisymm (Ordinal.zero_le _))

theorem restrict_before {i : O} (hi : i < c) (t : p i)
    (incl : ∀ j < i, p j → q j) : (part c p).before i ≤ mass c q := by
  have sub : ∀ j ≤ i, p j → (part c p).before j ≤ (part c q).before j := by
    intro j
    induction j using Ordinal.induction with
    | h j ih =>
      intro l pj
      by_contra! lt
      obtain ⟨k,hk,eq⟩ := (part c p).full _ (lt.trans_le ((part c p).bound _))
      have kj := (part c p).ordered _ hk _ ⟨l.trans_lt hi,pj⟩ (eq.trans_lt lt)
      exact ((part c q).step _ _ ⟨hk.1,incl _ (kj.trans_le l) hk.2⟩ kj).not_le
        (eq.ge.trans (ih _ kj (kj.le.trans l) hk.2))
  exact (sub i le_rfl t).trans ((part c _).bound _)

theorem principalBill (ha : Principal (· ♯ ·) a) (hb : Principal (· ♯ ·) b)
    (ih : ∀ i < a, Works i b) (jh : ∀ j < b, Works a j) : Works a b := by
  intro c X Y Z S x y z p
  let P := a ⨳ b
  have pr := principal_product ha hb
  rw [principal_fixed ha,principal_fixed hb]
  let R : Days := fun i => ∃ e ∈ S, Z e i
  by_cases sm : mass c R ≤ P
  · exact (leading_le_self _).trans sm
  obtain ⟨i,⟨hi,d,sd,v⟩,eq⟩ := (part c R).full _ (lt_of_not_ge sm)
  have before (t : Scale) (st : t ∈ S) (l : O) (hl : l < c) (tl : Z t l) :
      weight c (fun u => ∃ v ∈ S, t.val < v.val ∧ Z v u) < P := by
    obtain ⟨m,n,o,q⟩ := p t st
    obtain ⟨⟨r,hr,xr⟩,⟨s,hs,ys⟩⟩ := paid_pos hl tl q
    let A := {u | u ∈ S ∧ Paid r b c X Y Z u}
    let B := {u | u ∈ S ∧ Paid a s c X Y Z u}
    have ax : Sorted r X := fun h u l => x h (u.trans hr) (l.trans hr)
    have bys : Sorted s Y := fun h u l => y h (u.trans hs) (l.trans hs)
    have aa : cost c Z A < P := (ih r hr ax y z (S := A) (fun _ h => h.2)).trans_lt
      (by rw [principal_fixed hb]; exact nmul_lt_nmul_of_pos_right ((leading_le_self _).trans_lt hr) ((Ordinal.zero_le _).trans_lt hs))
    have bb : cost c Z B < P := (jh s hs x bys z (S := B) (fun _ h => h.2)).trans_lt
      (by rw [principal_fixed ha]; exact nmul_lt_nmul_of_pos_left ((leading_le_self _).trans_lt hs) ((Ordinal.zero_le _).trans_lt hr))
    refine (wmerge (q := fun u => ∃ v ∈ A, Z v u) (r := fun u => ∃ v ∈ B, Z v u) ?_).trans_lt
      (max_lt_iff.mpr ⟨aa,bb⟩)
    rintro u _ ⟨v,sv,lt,vu⟩
    obtain ⟨a',b',ab',h'⟩ := p v sv
    rw [← o,← ab'] at lt
    rcases lt_or_ge m.val a'.val with am|am
    · exact .inl ⟨v,⟨sv,a',b',ab',h'.trans (nmul_le_nmul_right
        (wmono (fun _ l h => ⟨x am l hr h xr,h⟩)) _)⟩,vu⟩
    have bn : n.val < b'.val := lt_of_not_ge fun h =>
      lt.not_le (mul_le_mul am h b'.pos.le m.pos.le)
    exact .inr ⟨v,⟨sv,a',b',ab',h'.trans (nmul_le_nmul_left
      (wmono (fun _ l h => ⟨y bn l hs h ys,h⟩)) _)⟩,vu⟩
  have last : ∀ t ∈ S, ∀ l < c, Z t l → d.val ≤ t.val := by
    intro t st l hl tl
    by_contra! ht
    apply (small (before t st l hl tl) pr).not_le
    rw [← eq]
    apply restrict_before hi (show R i from ⟨d,sd,v⟩)
    rintro j ji ⟨f,sf,fj⟩
    exact ⟨f,sf,ht.trans_le (le_of_not_gt (fun u => ji.asymm (z u hi (ji.trans hi) v fj))),fj⟩
  have fin : weight c (Z d) ≤ P := by
    obtain ⟨m,n,_,w⟩ := p d sd
    exact w.trans (nmul_le_nmul_right ((leading_le_self _).trans (mass_bd _ _)) _ |>.trans
      (nmul_le_nmul_left ((leading_le_self _).trans (mass_bd _ _)) _))
  refine (wmerge (q := fun u => ∃ f ∈ S, d.val < f.val ∧ Z f u) (r := Z d) ?_).trans
    (max_le (before d sd i hi v).le fin)
  rintro l hl ⟨f,sf,fl⟩
  rcases (last f sf l hl fl).eq_or_lt with h|h
  · exact .inr ((ext_val h).symm ▸ fl)
  exact .inl ⟨f,sf,h,fl⟩

theorem packing (a b : O.{u}) : Works a b := by
  induction a using Ordinal.induction generalizing b with
  | h a ih =>
    rcases decompose a with ha|⟨l,hl,r,hr,e,_⟩
    · induction b using Ordinal.induction with
      | h b jh =>
        rcases decompose b with hb|⟨l,hl,r,hr,e,_⟩
        · exact principalBill ha hb (fun i h => ih i h b) jh
        · exact e ▸ swap (bisectBill (swap (jh l hl)) (swap (jh r hr)))
    · exact e ▸ bisectBill (ih l hl b) (ih r hr b)

end Dissertation.B052
