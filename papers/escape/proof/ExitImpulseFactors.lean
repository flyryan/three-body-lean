import ExitAngleFinal

/-! Derivative of the scalar factors of a single force primitive. -/
namespace Three.ExitImpulse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


def tilt (v q : Point) (i : Edge) := 1-center v q i/size v q i

lemma inv_rate (p : Scalene v) (u : HasDerivAt X Y t) (e : Apart (X t)) (i : Edge) :
    HasDerivAt (fun s => (size v (X s) i)⁻¹)
      ((size v (X t) i)⁻¹^3*(-(center v (X t) i*center v Y i)-radial v (X t) i Y)) t := by
  have a:=size_ne p e i
  convert! (size_rate p u e i).inv a using 1
  field_simp
  ring

lemma ratio_aux (τ α y b r : ℝ) (n : r≠0) (e : r^2=τ^2+b) :
    -((α*r-τ*((τ*α+y)/r))/r^2)=r⁻¹^3*(τ*y-b*α) := by
  rw [show b=r^2-τ^2 by linarith]
  field_simp
  ring

lemma tilt_rate (p : Scalene v) (u : HasDerivAt X Y t) (e : Apart (X t)) (i : Edge) :
    HasDerivAt (fun s => tilt v (X s) i)
      ((size v (X t) i)⁻¹^3*(center v (X t) i*radial v (X t) i Y-
        liftSq v (X t) i*center v Y i)) t := by
  have a:=size_ne p e i
  unfold tilt
  rw [←ratio_aux _ _ _ _ _ a (size_sq v (X t) i)]
  exact ((center_rate u v i).div (size_rate p u e i) a).const_sub 1

end
end Three.ExitImpulse
