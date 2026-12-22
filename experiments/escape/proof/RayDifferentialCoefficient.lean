import RayDifferentialObserve

/-! Continuity alone in the multiplying coefficient is sufficient at a zero. -/
namespace Three.RayDifferential
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {Z : ℝ → Point}

lemma rb_smooth (p : Apart v) (a : Ahead v (X t))
    (u : HasDerivAt X b t) (k : HasDerivAt Z Y t) (i : Edge) :
    DifferentiableAt ℝ (fun r=>rateB v (X r) i (Z r)) t := by
  have S:=(size_rate p a u i).differentiableAt
  have F:=(factor_rate p a u i).differentiableAt
  have C:=(center_rate u v i).differentiableAt
  have L:=(center_rate k v i).differentiableAt
  have R : DifferentiableAt ℝ (fun r=>rateR v (X r) i (Z r)) t := by
    simp only [rateR_apply]
    exact ((dot_smooth u k i).div_const _).div S (a.pos p i).ne'
  simp only [rateB,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  exact (F.pow 2).neg.mul ((((S.const_mul 2).add C).mul R).add (S.mul L))

end
end Three.RayDifferential
