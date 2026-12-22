import ExitTiltLineFinal

/-! The two planar components of the differentiated impulse. -/
namespace Three.ExitTiltSingle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma first (p : Scalene v) (a : ExitTiltLine.Frame m v q) (Y : Point) (i : Edge) :
    cyc v i ⋆₃ direct i (diff v q i Y)=
      (size v q i)⁻¹^3*(-(center v q i*center v Y i)-radial v q i Y)*speed v i := by
  rw [cyc,same_dot,combine ((a.regular p) i).ne',dot_add,dot_mul,dot_add,
    dot_mul,delta_perp p,dot_mul,beta_perp p,mul_zero,mul_zero,add_zero,add_zero]
  rfl

lemma second (p : Scalene v) (a : ExitTiltLine.Frame m v q) (Y : Point) (i : Edge) :
    J v i ⋆₃ direct i (diff v q i Y)=
      tilt v q i*((alt m v i^2)⁻¹*(speed v i*radial v q i Y/alt m v i-
        (2*radial v q i Y)*((alt m v i)⁻¹*speed v i)))+
      ((size v q i)⁻¹^3*(center v q i*radial v q i Y-alt m v i^2*center v Y i))*
        ((alt m v i)⁻¹*speed v i) := by
  have z : J v i ⋆₃ direct i (edgeAt v i)=0 := cross_dot_r _ _
  rw [combine ((a.regular p) i).ne',delta_apply]
  simp only [map_add,map_smul,map_sub,dot_add,dot_sub,dot_mul,a.height,z,mul_zero,
    zero_add,lateral_impact p a,ExitTiltLine.transverse p a,ExitSpinPlane.height p]

end
end Three.ExitTiltSingle
