import SurrealAnalysis.Transfer.P2FieldUnary

/-! O-minimality on the real line suffices for the avoidance and
displacement arguments. No continuity of a chosen section is required. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open Set FirstOrder FirstOrder.Language
open scoped Classical

def Pieces (s : Set ℝ) := ∃ n : ℕ, ∃ C : Fin n → Set ℝ,
  (∀ i, OrdConnected (C i)) ∧ s = ⋃ i, C i

def FieldMinimal : Prop :=
  ∀ (I : Type) [Finite I] (φ : fieldGraph.Formula I) (i : I) (v : I → ℝ),
    Pieces {x | φ.Realize (Function.update v i x)}

theorem pieces_of {I : Type} [Finite I] (o : FieldMinimal)
    {P : (I → ℝ) → Prop} (e : Express P) (i : I) (v : I → ℝ) :
    Pieces {x | P (Function.update v i x)} := by
  obtain ⟨φ,k⟩ := e
  convert o I φ i v using 1
  ext x
  exact (k _).symm

theorem Pieces.fibres {s : Set ℝ} (h : Pieces s) : s.Finite ∨ HasInterval s := by
  obtain ⟨n,C,k,rfl⟩ := h
  by_cases l : ∀ i, (C i).Subsingleton
  · exact Or.inl (finite_iUnion fun i => (l i).finite)
  push_neg at l
  obtain ⟨i,p⟩ := l
  obtain ⟨x,a,y,b,t⟩ := not_subsingleton_iff.mp p
  right
  have g {x y} (a : x ∈ C i) (b : y ∈ C i) (t : x < y) : HasInterval (⋃ i, C i) :=
    ⟨x,y,t,fun _ m => mem_iUnion.mpr ⟨i,(k i).out a b ⟨m.1.le,m.2.le⟩⟩⟩
  exact (lt_or_gt_of_ne t).elim (g a b) (g b a)

theorem Pieces.ray {s : Set ℝ} (h : Pieces s) :
    BddAbove s ∨ ∃ R, ∀ t > R, t ∈ s := by
  obtain ⟨n,C,k,rfl⟩ := h
  by_cases l : ∀ i, BddAbove (C i)
  · choose b hb using l
    obtain ⟨r,p⟩ := (finite_range b).bddAbove
    refine Or.inl ⟨r,fun x hx => ?_⟩
    obtain ⟨i,k⟩ := mem_iUnion.mp hx
    exact (hb i k).trans (p (mem_range_self i))
  push_neg at l
  obtain ⟨i,p⟩ := l
  rw [not_bddAbove_iff] at p
  obtain ⟨x,a,_⟩ := p 0
  refine Or.inr ⟨x,fun t g => ?_⟩
  obtain ⟨y,b,r⟩ := p t
  exact mem_iUnion.mpr ⟨i,(k i).out a b ⟨g.le,r.le⟩⟩

theorem tame_graph (o : FieldMinimal) {f : ℝ → ℝ} (e : Graph f) : UnaryTame f := by
  constructor
  · have h := pieces_of o e.locus () (fun _ => 0)
    simp [Function.update] at h
    exact h.ray
  intro t c
  have h := pieces_of o e.fibre 0 ![0,t,c]
  simp [Function.update, show (2 : Fin 3) ≠ 0 by decide] at h
  exact h.fibres

theorem graph_ray (o : FieldMinimal) {f : ℝ → ℝ} (e : Graph f)
    (l : ∀ t > 0, t < f t) (T : ℝ) : ∃ R, ∀ y > R, ∃ t > T, f t = y := by
  have h := pieces_of o e.image 0 ![0,T]
  simp [Function.update] at h
  rcases h.ray with ⟨b,q⟩|r
  · obtain ⟨t,g⟩ := exists_gt (max (max T b) 0)
    obtain ⟨u,v⟩ := max_lt_iff.mp g
    obtain ⟨w,z⟩ := max_lt_iff.mp u
    exact ((z.trans (l t v)).not_le (q (show ∃ s > T, f s = f t from ⟨t,w,rfl⟩))).elim
  exact r

theorem ray_selection (c : FieldChoice.{u}) (o : FieldMinimal) (K : Type u) :
    RaySelection K := by
  intro S h
  obtain ⟨f,l,k⟩ := sections c S h
  refine ⟨f,l,fun x m => ⟨tame_graph o (k x),graph_ray o (k x) ?_⟩⟩
  exact fun t p => l t p _ ((marked_iff _ _).mp m)

end Dissertation.Phase2.Witness.Naturals
