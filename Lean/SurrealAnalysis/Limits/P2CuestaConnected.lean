import SurrealAnalysis.Limits.P2CuestaTopology

/-! §2.4.3. Connectedness and the RSS intermediate value theorem.
Each cover is indexed in Type u, with unrestricted subclass membership. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B025
variable {U V X : Set Surreal.{u}} {a b s t x : Surreal.{u}}

def PartitionOn (X U V : Set Surreal.{u}) := ∀ x ∈ X, x ∈ U ↔ x ∉ V

def Connected (T : Set Surreal.{u} → Prop) (X : Set Surreal.{u}) :=
  ∀ U V, T U → T V → PartitionOn X U V →
    ∀ s ∈ X, ∀ t ∈ X, s ∈ U → t ∈ V → False

theorem PartitionOn.symm (p : PartitionOn X U V) : PartitionOn X V U := by
  intro x hx
  rw [p x hx,not_not]

namespace Split

def Upper (s t : Surreal.{u}) (U : Set Surreal.{u}) (y : Surreal.{u}) :=
  y ∈ Set.Icc s t ∧ ∀ x ∈ Set.Icc s t, x ∈ U → x ≤ y

theorem right_endpoints (h : RSSOpen U) (outside : t ∉ U) (s : Surreal.{u}) :
    ∃ I : Type u, ∃ R : I → Surreal.{u},
      (∀ x ∈ Set.Icc s t, x ∈ U → ∃ i, x < R i) ∧
      (∀ i y, Upper s t U y → R i ≤ y) := by
  obtain ⟨I,l,r,k⟩ := h
  let J := {i : I // ∃ x ∈ Set.Icc s t, l i < x ∧ ↑x < r i}
  have finite (i : J) : ∃ b : Surreal.{u}, r i = ↑b ∧ b ≤ t := by
    obtain ⟨x,hx,p,_⟩ := i.property
    exact WithTop.le_coe_iff.mp (le_of_not_gt fun v =>
      outside ((k t).mpr ⟨i,p.trans_le (WithBot.coe_le_coe.mpr hx.2),v⟩))
  choose R hR bound using finite
  refine ⟨J,R,?_,?_⟩
  · intro x hx u
    obtain ⟨i,a,b⟩ := (k x).mp u
    let j : J := ⟨i,x,hx,a,b⟩
    exact ⟨j,WithTop.coe_lt_coe.mp (b.trans_eq (hR j))⟩
  · intro i y hy
    obtain ⟨x,hx,p,q⟩ := i.property
    have f := hy.2 _ hx ((k x).mpr ⟨i,p,q⟩)
    by_contra! g
    obtain ⟨w,v,m⟩ := dense g
    have b : w ∈ Set.Icc s t := ⟨hy.1.1.trans v.le,m.le.trans (bound i)⟩
    exact v.not_le (hy.2 _ b ((k w).mpr ⟨i,p.trans_le (WithBot.coe_le_coe.mpr (f.trans v.le)),
      (WithTop.coe_lt_coe.mpr m).trans_eq (hR i).symm⟩))

theorem upper_side (p : PartitionOn (Set.Icc s t) U V)
    (q : ∀ x ∈ Set.Icc s t, x ∈ U → ∀ y, Upper s t U y → x < y)
    {y : Surreal.{u}} (h : Upper s t U y) : y ∈ V :=
  (p.symm _ h.1).mpr fun u => (q y h.1 u y h).false

theorem move_down (p : PartitionOn (Set.Icc s t) U V)
    {y z : Surreal.{u}} (h : Upper s t U y) (sz : s ≤ z) (zy : z ≤ y)
    (v : ∀ x, z < x → x ≤ y → x ∈ V) : Upper s t U z :=
  ⟨⟨sz,zy.trans h.1.2⟩,fun x hx u => le_of_not_gt fun g =>
    (p _ hx).mp u (v _ g (h.2 x hx u))⟩

theorem smaller_upper (p : PartitionOn (Set.Icc s t) U V)
    (o : LocalOpen V) (st : s ≤ t) (hs : s ∈ U)
    (q : ∀ x ∈ Set.Icc s t, x ∈ U → ∀ y, Upper s t U y → x < y)
    {y : Surreal.{u}} (h : Upper s t U y) : ∃ z, Upper s t U z ∧ z < y := by
  have l := q s ⟨le_rfl,st⟩ hs _ h
  obtain ⟨a,b,r,w,g⟩ := o _ (upper_side p q h)
  obtain ⟨z,m,n⟩ := dense (max_lt l r)
  obtain ⟨u,v⟩ := max_lt_iff.mp m
  exact ⟨z,move_down p h u.le n.le (fun x f k => g ⟨v.trans f,k.trans_lt w⟩),n⟩

theorem left_endpoints (h : RSSOpen V) (p : PartitionOn (Set.Icc s t) U V)
    (outside : s ∉ V) (q : ∀ y, Upper s t U y → y ∈ V) :
    ∃ J : Type u, ∃ L : J → Surreal.{u},
      (∀ y, Upper s t U y → ∃ j, L j < y) ∧ (∀ j, Upper s t U (L j)) := by
  obtain ⟨I,l,r,k⟩ := h
  let J := {i : I // ∃ y, Upper s t U y ∧ l i < y ∧ ↑y < r i}
  have finite (i : J) : ∃ a : Surreal.{u}, l i = ↑a ∧ s ≤ a := by
    obtain ⟨y,hy,_,v⟩ := i.property
    exact WithBot.coe_le_iff.mp (le_of_not_gt fun g =>
      outside ((k s).mpr ⟨i,g,(WithTop.coe_le_coe.mpr hy.1.1).trans_lt v⟩))
  choose L hL bound using finite
  refine ⟨J,L,?_,?_⟩
  · intro y hy
    obtain ⟨i,a,b⟩ := (k y).mp (q y hy)
    let j : J := ⟨i,y,hy,a,b⟩
    exact ⟨j,WithBot.coe_lt_coe.mp ((hL j).symm.trans_lt a)⟩
  · intro i
    obtain ⟨y,hy,u,v⟩ := i.property
    have b : L i < y := WithBot.coe_lt_coe.mp ((hL i).symm.trans_lt u)
    exact move_down p hy (bound i) b.le (fun x g f => (k x).mpr
      ⟨i,(hL i).trans_lt (WithBot.coe_lt_coe.mpr g),(WithTop.coe_le_coe.mpr f).trans_lt v⟩)

theorem impossible (h : RSSOpen U) (k : RSSOpen V) (p : PartitionOn (Set.Icc s t) U V)
    (st : s ≤ t) (hs : s ∈ U) (ht : t ∈ V) : False := by
  obtain ⟨I,R,a,b⟩ := right_endpoints h ((p.symm t ⟨st,le_rfl⟩).mp ht) s
  have q (x) (hx : x ∈ Set.Icc s t) (u : x ∈ U) (y) (hy : Upper s t U y) : x < y := by
    obtain ⟨i,hi⟩ := a x hx u
    exact hi.trans_le (b i y hy)
  obtain ⟨J,L,c,d⟩ := left_endpoints k p ((p s ⟨le_rfl,st⟩).mp hs)
    (fun _ => upper_side p q)
  have separated (i : I) (j : J) : R i < L j := by
    obtain ⟨z,hz,l⟩ := smaller_upper p k.local_open st hs q (d j)
    exact (b i z hz).trans_lt l
  obtain ⟨w,v,f⟩ := interpolate R L separated
  obtain ⟨i,hi⟩ := a s ⟨le_rfl,st⟩ hs
  obtain ⟨j,hj⟩ := c t ⟨⟨st,le_rfl⟩,fun _ hx _ => hx.2⟩
  have g : Upper s t U w := by
    refine ⟨⟨(hi.trans (v i)).le,((f j).trans hj).le⟩,fun x hx u => ?_⟩
    obtain ⟨i,hi⟩ := a x hx u
    exact (hi.trans (v i)).le
  obtain ⟨j,hj⟩ := c w g
  exact hj.asymm (f j)

end Split

theorem rss_connected (h : X.OrdConnected) : Connected RSSOpen X := by
  intro U V u v p s hs t ht a b
  rcases le_total s t with l|l
  · exact Split.impossible u v (fun x hx => p _ (h.out hs ht hx)) l a b
  · exact Split.impossible v u (fun x hx => p.symm _ (h.out ht hs hx)) l b a

end Dissertation.Phase2.Cuesta
