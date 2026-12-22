import ExitTiltLineFrame

/-! Two projections of an arbitrary increment and its impact on the velocity line. -/
namespace Three.ExitTiltLine
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma scalar (p : Scalene v) (Y : Point) (i : Edge) :
    cyc v i ⋆₃ cyc Y i=speed v i*center v Y i := by
  rw [cyc,cyc,same_dot,ExitLine.center,mul_div_cancel₀ _ (p.positive i).ne']
  rfl

lemma lateral_scalar (p : Scalene v) (a : Frame m v q) (Y : Point) (i : Edge) :
    J v i ⋆₃ cyc Y i=speed v i*radial v q i Y/alt m v i := by
  apply (eq_div_iff (live p m i)).mpr
  rw [mul_comm _ (alt m v i),←mul_dot,←a.signed,cyc,same_dot,
    radial_apply,mul_div_cancel₀ _ (p.positive i).ne']

lemma lateral_impact (p : Scalene v) (a : Frame m v q) (Y : Point) (i : Edge) :
    J v i ⋆₃ direct i (impact v i Y)=speed v i*radial v q i Y/alt m v i := by
  rw [←lateral_scalar p a Y i,impact_apply,map_sub,map_smul,dot_sub,dot_mul]
  change _-center v Y i*(J v i ⋆₃ cyc v i)=_
  rw [dot_comm (J v i) (cyc v i),ortho,mul_zero,sub_zero]
  rfl

end
end Three.ExitTiltLine
