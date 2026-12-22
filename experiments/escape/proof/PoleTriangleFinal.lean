import PoleTriangleTransverse

/-! The first longitudinal residue has a fixed nonzero numerator. -/
namespace Three.PoleTriangle
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair PoleEdge
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} 

def along (a b c x y A B s : ℝ) :=
  line a b x y (-A) B s +
  line b c y (x+y) (-B) (A-B) s +
  line c a (x+y) x (A-B) A s

lemma along_one (e : Clock a b c x y) (A B : ℝ) :
    Read a (along a b c x y A B)
      ((A*y+B*x)/((x+y)*y*(shift3 a b x y)^2)) := by
  have k : Read a (line b c y (x+y) (-B) (A-B)) 0 :=
    other e.diff e.ac.symm _ _ _ _ _
  apply (((line_at e.diff x y (-A) B).sum k).sum
      (line_end e.ac (x+y) x (A-B) A)).replace (.of_forall (fun _=>rfl))
  rw [e.left_shift,neg_sq]
  have x0:=e.left
  have y0:=e.right
  have z0:=e.nz
  have z:0<x+y:=by positivity
  field_simp
  ring

end
end Three.PoleTriangle
