import ExitTiltSumFinal

/-! The directed part of an interaction in the four clock coordinates. -/
namespace Three.ExitTiltEntry
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma scalar_side (a b c q u x t r s z : ℝ) (h : a≠0) (k : b≠0) :
    a*b*(r⁻¹^3*((x-t*u)*(z⁻¹*c+((1-s/z)/b)*(-q))+
      ((-u*a^2-t*x)/a)*(z⁻¹*q+((1-s/z)/b)*c)))=
    ExitPolar.side a b c q u x (ExitPolar.poles t r) (ExitPolar.poles s z) := by
  change _=a*(x*r⁻¹^3-u*(t*r⁻¹^3))*(b*c*z⁻¹-q*(1-s/z)) +
    (-u*a^2*r⁻¹^3-x*(t*r⁻¹^3))*(b*q*z⁻¹+c*(1-s/z))
  generalize r⁻¹=R
  generalize z⁻¹=Z
  generalize 1-s/z=W
  field_simp
  ring

def basis (v q : Point) (i : Edge) := ExitPolar.poles (center v q i) (size v q i)

lemma tilt_one (v q : Point) (i : Edge) : basis v q i 1=tilt v q i := rfl

end
end Three.ExitTiltEntry
