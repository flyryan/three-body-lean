module

public import ThreeBody.SpatialNumberVectors

/-! # Finding a nonsingular coordinate choice by strict inequalities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def side (p : Point) (b : Bool) : Number :=
  ((distance p).plus (if b then p.z else p.z.negate)).half

@[simp] lemma val_side (p : Point) (b : Bool) : (side p b).val = sideSize (vec p) b := by
  cases b <;> simp [side,sideSize] <;> rfl

def testSide (p : Point) (b : Bool) (j : ℕ) : Bool :=
  decide (0 < lower ((side p b).data (scale 0 j)))

lemma side_positive {p : Point} {b : Bool} {j : ℕ} (h : testSide p b j = true) :
    0 < (side p b).val :=
  (side p b).rep.positive_iff.mp ⟨_,of_decide_eq_true h⟩

lemma can_select {p : Point} (h : vec p ≠ 0) :
    ∃ j, (testSide p true j || testSide p false j) = true := by
  have hp : 0 < (side p (prefer (vec p))).val := by rw [val_side]; exact prefer_pos h
  obtain ⟨j,hj⟩ := ((scale_top 0).eventually ((side _ _).rep.positive hp)).exists
  have ht : testSide p (prefer (vec p)) j = true := decide_eq_true hj
  refine ⟨j,?_⟩
  cases he : prefer (vec p) <;> rw [he] at ht <;> simp [ht]

def selectSide (p : Point) (h : vec p ≠ 0) : Bool :=
  testSide p true (Nat.find (can_select h))

theorem selected (p : Point) (h : vec p ≠ 0) : 0 < (side p (selectSide p h)).val := by
  have ht := Nat.find_spec (can_select h)
  unfold selectSide
  cases he : testSide p true (Nat.find (can_select h))
  · rw [he] at ht
    exact side_positive (by simpa using ht : testSide p false (Nat.find (can_select h)) = true)
  exact side_positive he

def edge (p : Point) (b : Bool) (h : 0 < (side p b).val) : Spinor :=
  let d := (side p b).root
  let two := (known 2).times d
  have ht : 0 < two.val := by
    simp only [two,d,Number.val_times,Number.val_known,Number.val_root]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr h)
  let x := p.x.quotient two ht
  let y := p.y.quotient two ht
  if b then ⟨d,known 0,x,y.negate⟩ else ⟨x,y,d,known 0⟩

theorem edge_value (p : Point) (b : Bool) (h : 0 < (side p b).val) :
    four (edge p b h) = edgeRoot (vec p) b := by
  cases b <;> simp [edge,four,edgeRoot] <;> exact ⟨rfl,rfl⟩

end ThreeBody.Space.Enclosures
