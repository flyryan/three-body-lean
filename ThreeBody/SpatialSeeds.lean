module

public import ThreeBody.SpatialSeries

/-! # Two overlapping formulas for each starting edge, with no limit operation -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

abbrev Choices := Bodies Bool

def sideSize (x : E) (b : Bool) := (‖x‖ + if b then x 2 else -x 2) / 2

def edgeRoot (x : E) (b : Bool) : U :=
  let d := Real.sqrt (sideSize x b)
  if b then !₂[d,0,x 0/(2*d),-(x 1/(2*d))] else !₂[x 0/(2*d),x 1/(2*d),d,0]

lemma edge_root (x : E) (b : Bool) (h : 0 < sideSize x b) : Space.Q (edgeRoot x b) = x := by
  have hp := Real.sqrt_pos.mpr h
  have hs := Real.sq_sqrt h.le
  cases b
  · exact section_south hp hs
  exact section_north hp hs

lemma side_nonzero {x : E} {b : Bool} (h : 0 < sideSize x b) : x ≠ 0 := by
  rintro rfl
  cases b <;> simp [sideSize] at h

def prefer (x : E) := decide (0 ≤ x 2)

lemma prefer_pos (h : x ≠ 0) : 0 < sideSize x (prefer x) := by
  have hx := norm_pos_iff.mpr h
  rw [sideSize,prefer]
  split
  · rename_i h
    have := of_decide_eq_true h
    positivity
  rename_i hn
  have : x 2 < 0 := lt_of_not_ge (fun h => hn (decide_eq_true h))
  exact div_pos (add_pos hx (neg_pos.mpr this)) (by norm_num)

def preferred (X : Triple3) : Choices :=
  (prefer (X.2.1-X.1),prefer (X.2.2-X.2.1),prefer (X.1-X.2.2))

structure Covers (i : Choices) (X : Triple3) : Prop where
  first : 0 < sideSize (X.2.1-X.1) i.1
  second : 0 < sideSize (X.2.2-X.2.1) i.2.1
  last : 0 < sideSize (X.1-X.2.2) i.2.2

variable {X : Triple3} {i : Choices}

theorem preferred_covers (h : Sundman.ordinary X) : Covers (preferred X) X := by
  obtain ⟨a,b,c⟩ := (ordinary_edges X).mp h
  exact ⟨prefer_pos a,prefer_pos b,prefer_pos c⟩

lemma Covers.ordinary (H : Covers i X) : Sundman.ordinary X :=
  (ordinary_edges X).mpr ⟨side_nonzero H.first,side_nonzero H.second,side_nonzero H.last⟩

def rootTriple (X : Triple3) (i : Choices) : Bodies U :=
  (edgeRoot (X.2.1-X.1) i.1,edgeRoot (X.2.2-X.2.1) i.2.1,edgeRoot (X.1-X.2.2) i.2.2)

theorem Covers.roots (H : Covers i X) :
    Space.Q (rootTriple X i).1 = X.2.1-X.1 ∧ Space.Q (rootTriple X i).2.1 = X.2.2-X.2.1 ∧
    Space.Q (rootTriple X i).2.2 = X.1-X.2.2 :=
  ⟨edge_root _ _ H.first,edge_root _ _ H.second,edge_root _ _ H.last⟩

lemma Covers.positive (H : Covers i X) :
    0 < ‖(rootTriple X i).1‖^2 ∧ 0 < ‖(rootTriple X i).2.1‖^2 ∧
    0 < ‖(rootTriple X i).2.2‖^2 := by
  obtain ⟨a,b,c⟩ := H.roots
  rw [←Q_norm,←Q_norm,←Q_norm,a,b,c]
  simp only [norm_pos_iff]
  exact (ordinary_edges X).mp H.ordinary

end ThreeBody.Space
