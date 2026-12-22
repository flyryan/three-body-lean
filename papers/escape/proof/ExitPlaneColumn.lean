import ExitPlaneDiagram

/-! One column for each pair force, with the inverse cube removed. -/
namespace Three.ExitPlane
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve 
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


def coupling (m : Data) (j i : Edge) : ℝ :=
  match j with
  | .x => -m.leftMass i
  | .y => -m.rightMass i
  | .z => -(m.leftMass i+m.rightMass i)

def cov (v w : Point) (j : Edge) := edgeAt v j ⋆₃ edgeAt w j

def col (m : Data) (v w : Point) (i j : Edge) :=
  coupling m j i * (edgeAt v j ⋆₃ edgeAt w i)

lemma split (m : Data) (v w : Point) (j : Edge) :
    cov v (PathForce.A m w) j =
      invCube w .x * col m v w .x j + invCube w .y * col m v w .y j +
      invCube w .z * col m v w .z j := by
  cases j <;> simp only [cov,at_z,field_left,field_right,dot_add,dot_mul,
    col,coupling,Data.leftMass,Data.rightMass] <;> ring

lemma row (m : Data) (v : Point) (j : Edge) :
    col m v v .x j + col m v v .y j + col m v v .z j =
      -(m.m₁+m.m₂+m.m₃)*speed v j := by
  cases j <;> simp only [speed,norm2,col,coupling,Data.leftMass,
    Data.rightMass,at_z,dot_add] <;> ring

lemma linear (m : Data) (v w : Point) (j i : Edge) (s : ℝ) :
    col m v (s • v+w) i j = col m v v i j*s+col m v w i j := by
  rw [col,col,col,PathForce.edge_add,PathForce.edge_smul,dot_add,dot_mul]
  ring

end
end Three.ExitPlane
