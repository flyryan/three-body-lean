import ImpulseIntegerPoints

/-! The transverse part of the unit Newtonian acceleration at the velocity configuration. -/
namespace Three.ImpulseInteger
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable (m : Data)

private lemma rows (i : Fin 3) :
    edgeAt (PathForce.A m speeds) .x i =
      -((m.m₁+m.m₂)*(3⁻¹^3)*(![3,0,0] : V ℝ) i -
        m.m₃*(5⁻¹^3)*(![-3,4,0] : V ℝ) i +
        m.m₃*(4⁻¹^3)*(![0,4,0] : V ℝ) i) := by
  rw [at_x]
  simp only [PathForce.A,PathForce.coeff,Sum.elim_inl,Data.leftMass,PathForce.component,
    vx,vy,vz,dx,dy,dz,PathForce.axis,id_eq]
  ring

private lemma cols (i : Fin 3) :
    edgeAt (PathForce.A m speeds) .y i =
      -((m.m₂+m.m₃)*(5⁻¹^3)*(![-3,4,0] : V ℝ) i -
        m.m₁*(3⁻¹^3)*(![3,0,0] : V ℝ) i +
        m.m₁*(4⁻¹^3)*(![0,4,0] : V ℝ) i) := by
  rw [at_y]
  simp only [PathForce.A,PathForce.coeff,Sum.elim_inr,Data.rightMass,PathForce.component,
    vx,vy,vz,dx,dy,dz,PathForce.axis,id_eq]
  ring

lemma Dx : D (PathForce.A m) .x seed = ![0,-61*m.m₃/2000,0] := by
  funext i
  fin_cases i <;> norm_num [D,seed,normal,vx,dot3,rows] <;> ring

lemma Dy : D (PathForce.A m) .y seed = ![37*m.m₁/900,37*m.m₁/1200,0] := by
  funext i
  fin_cases i <;> norm_num [D,seed,normal,vy,dot3,cols] <;> ring

lemma Dz : D (PathForce.A m) .z seed = ![-98*m.m₂/1125,0,0] := by
  funext i
  fin_cases i <;> norm_num [D,seed,normal,vz,dot3,at_z,rows,cols,vx,vy] <;> ring

end
end Three.ImpulseInteger
