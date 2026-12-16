module

public import ThreeBody.SpatialWeighRationalProof

/-! # The inverse works in both directions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

variable {A B C x y z u v w p q r a b c : ℝ}

lemma det_cycle (a b c x y z : ℝ) :
    determinant b c a y z x = determinant a b c x y z := by
  unfold determinant
  ring

def piece (a b c x y z p q r : ℝ) :=
  ((b*c-y*c-z*b)*p+x*c*q+x*b*r) / determinant a b c x y z

theorem right_inverse (hd : determinant a b c x y z ≠ 0) (p q r : ℝ) :
    a*piece a b c x y z p q r -
      x*(piece a b c x y z p q r + piece b c a y z x q r p + piece c a b z x y r p q) = p := by
  unfold piece
  rw [det_cycle b c a y z x,det_cycle a b c x y z]
  field_simp
  unfold determinant
  ring

theorem solve_back (A B C p q r : ℝ) (hs : 0 < area A B C) (hu : 0 < weight A B C) :
    forceAt A B C (solve A B C p q r + solve B C A q r p + solve C A B r p q)
      (solve A B C p q r) = p := by
  have h := right_inverse (denominator _ _ _ hs hu) p q r
  change impulse A B C * solve A B C p q r -
    A*cube A*(solve A B C p q r + solve B C A q r p + solve C A B r p q) = p at h
  unfold forceAt
  linear_combination h

theorem solve_injective (A B C : ℝ) (hs : 0 < area A B C) (hu : 0 < weight A B C)
    (h : solve A B C p q r = solve A B C u v w)
    (g : solve B C A q r p = solve B C A v w u)
    (k : solve C A B r p q = solve C A B w u v) : p = u := by
  have he := solve_back A B C p q r hs hu
  rw [h,g,k,solve_back A B C u v w hs hu] at he
  exact he.symm

end ThreeBody.Space.Weighing
