import RayDifferentialCoefficient

/-! Only two first derivatives enter the transverse derivative of the acceleration correction. -/
namespace Three.RayDifferential
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {Z : ℝ → Point}

lemma derivative (p : Apart v) (a : Ahead v (X t)) (u : HasDerivAt X b t)
    (k : HasDerivAt Z Y t) (j : n ⋆₃ edgeAt v i=0) (x : n ⋆₃ edgeAt (X t) i=0)
    (z : n ⋆₃ edgeAt (Z t) i=0) :
    HasDerivAt (fun r=> n ⋆₃ diff v (X r) i (Z r))
      (OpenImpulse.factor v (X t) i * (n ⋆₃ edgeAt Y i) +
        rateB v (X t) i (Z t) * (n ⋆₃ edgeAt b i)) t := by
  simp only [RayPiece.projected j]
  exact (mixed (factor_rate p a u i).differentiableAt (look_rate k n i) z).add
    (mixed (rb_smooth p a u k i) (look_rate u n i) x)

lemma at_site (p : Apart v) (a : Ahead v (X t)) (u : HasDerivAt X b t)
    (k : HasDerivAt Z Y t) (j : Site e d T v (X t) i)
    (h : n ⋆₃ e=0) (z : n ⋆₃ edgeAt (Z t) i=0) :
    HasDerivAt (fun r=> n ⋆₃ diff v (X r) i (Z r))
      ((n ⋆₃ edgeAt Y i)/(2*T^2) - (e ⋆₃ edgeAt (Z t) i)*(n ⋆₃ edgeAt b i)/(d*T^3)) t := by
  have hv : n ⋆₃ edgeAt v i=0:=by rw [j.move,dot_mul,h,mul_zero]
  have hx : n ⋆₃ edgeAt (X t) i=0:=by rw [j.place,dot_mul,hv,mul_zero]
  have w:=derivative p a u k hv hx z
  rw [j.factor,j.rb] at w
  convert w using 1
  ring

end
end Three.RayDifferential
