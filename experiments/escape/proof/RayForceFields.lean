import RayFrameFinal

/-! Longitudinal impulse and transverse impulse derivative before the final projection. -/
namespace Three.RayForce
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} 

def radialSum (m : Data) (D H : Edge → ℝ) (i : Edge) :=
  tri fun j=>entries m i j/(D j^2 * H j)

def sideSum (m : Data) (D H p : Edge → ℝ) (i : Edge) :=
  tri fun j=>entries m i j*p j/(D j^3 * (2*H j^2))

def mixed (m : Data) (D H p : Edge → ℝ) (i : Edge) :=
  sideSum m D H p i / (2*H i^2) - radialSum m D H i * p i / (D i*H i^3)

lemma tri_scale (u : Edge → ℝ) (k : ℝ) :
    tri (fun j=>k*u j)=k*tri u := by rw [tri,tri,mul_add,mul_add]

lemma radial (k : RayFrame.On e D H v q) (m : Data) (g : ℝ) (i : Edge) :
    pos e (OpenImpulse.U m v g q) i = g*radialSum m D H i := by
  have l (j : Edge) : g*entries m i j/D j^3 * (e ⋆₃ piece v q j) =
      g*(entries m i j/(D j^2 * H j)) := by
    rw [(k j).value,dot_mul,(k j).unit]
    have d:=(k j).gap
    have t:=(k j).ahead
    field_simp
  rw [edge_U k,radialSum,←tri_scale]
  exact congrArg tri (funext l)

lemma side (k : RayFrame.On e D H v q) (m : Data) (g : ℝ) (i : Edge)
    (h : n ⋆₃ e=0) (b : Point) :
    pos n (DU m v g q b) i = g*sideSum m D H (pos n b) i := by
  have l (j : Edge) : g*entries m i j/D j^3 * (n ⋆₃ diff v q j b) =
      g*(entries m i j*pos n b j/(D j^3 * (2*H j^2))) := by
    rw [(k j).normal h,RayFrame.pos]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [edge_DU k,sideSum,←tri_scale]
  exact congrArg tri (funext l)

end
end Three.RayForce
