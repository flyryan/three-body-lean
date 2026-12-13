module

public import ThreeBody.SpatialChart

/-! # Choosing three valid charts from the given positions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

noncomputable def spinors (p : Triple Number) : Bodies U :=
  (four p.1,four p.2.1,four p.2.2)

def firstEdge (p : Trio) := diff3 p.2.1 p.1
def nextEdge (p : Trio) := diff3 p.2.2 p.2.1
def lastEdge (p : Trio) := diff3 p.1 p.2.2

def Ordinary (p : Trio) := Sundman.ordinary (points p)

variable {p : Trio}

theorem Ordinary.edges (h : Ordinary p) :
    vec (firstEdge p) ≠ 0 ∧ vec (nextEdge p) ≠ 0 ∧ vec (lastEdge p) ≠ 0 := by
  simpa only [firstEdge,nextEdge,lastEdge,vec_diff3,points] using (ordinary_edges _).mp h

def charts (p : Trio) (h : Ordinary p) : Choices :=
  (selectSide (firstEdge p) h.edges.1,selectSide (nextEdge p) h.edges.2.1,
   selectSide (lastEdge p) h.edges.2.2)

theorem charts_ok (p : Trio) (h : Ordinary p) : Covers (charts p h) (points p) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [val_side,charts,points,firstEdge,vec_diff3] using selected _ h.edges.1
  · simpa only [val_side,charts,points,nextEdge,vec_diff3] using selected _ h.edges.2.1
  · simpa only [val_side,charts,points,lastEdge,vec_diff3] using selected _ h.edges.2.2

def chooseRoot (x : Point) (h : vec x ≠ 0) :=
  memo4 (edge x (selectSide x h) (selected x h))

theorem chooseRoot_value (x : Point) (h : vec x ≠ 0) :
    four (chooseRoot x h) = edgeRoot (vec x) (selectSide x h) := by
  rw [chooseRoot,memo4_eq,edge_value]

lemma chooseRoot_size (x : Point) (h : vec x ≠ 0) : 0 < (normSq (chooseRoot x h)).val := by
  rw [val_normSq,←Q_norm,chooseRoot_value]
  have he := selected x h
  rw [val_side] at he
  rw [edge_root _ _ he]
  exact norm_pos_iff.mpr h

def roots (p : Trio) (h : Ordinary p) : Triple Number :=
  (chooseRoot (firstEdge p) h.edges.1,chooseRoot (nextEdge p) h.edges.2.1,
    chooseRoot (lastEdge p) h.edges.2.2)

theorem roots_value (p : Trio) (h : Ordinary p) :
    spinors (roots p h) = rootTriple (points p) (charts p h) := by
  simp only [roots,spinors,chooseRoot_value,rootTriple,charts,points,firstEdge,nextEdge,
    lastEdge,vec_diff3]

def perimeter (u : Triple Number) :=
  ((normSq u.1).plus (normSq u.2.1)).plus (normSq u.2.2)

theorem perimeter_pos (p : Trio) (h : Ordinary p) : 0 < (perimeter (roots p h)).val := by
  simp only [perimeter,Number.val_plus,roots]
  exact add_pos (add_pos (chooseRoot_size _ _) (chooseRoot_size _ _)) (chooseRoot_size _ _)

end ThreeBody.Space.Enclosures
