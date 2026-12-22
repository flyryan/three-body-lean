import ExitKernelImpact

/-! The radial reading is half the derivative of the normalized squared impact. -/
namespace Three.ExitKernel
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


lemma collect (p : Scalene v) (q : Point) (i : Edge) :
    radial v q i q = liftSq v q i := by
  have a:=(p.positive i).ne'
  rw [radial_apply,impact_apply,sub_dot,mul_dot,liftSq,center]
  change (speed q i - cov v q i/speed v i * cov v q i)/speed v i=
    speed q i/speed v i - (cov v q i/speed v i)^2
  field_simp

lemma radial_impact (p : Scalene v) (q Y : Point) (i : Edge) :
    (impact v i q ⋆₃ impact v i Y) = speed v i * radial v q i Y := by
  rw [impact_apply v Y,dot_sub,dot_mul,dot_comm _ (edgeAt v i),perp p,mul_zero,sub_zero,
    radial_apply,mul_div_cancel₀ _ (p.positive i).ne']

lemma length (p : Scalene v) (q : Point) (i : Edge) :
    (impact v i q ⋆₃ impact v i q) = speed v i * liftSq v q i := by
  rw [radial_impact p,collect p]

lemma free_center (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    center v (line s v q) i=s+center v q i := by
  rw [center,ExitLine.line,cov,PathForce.edge_add,PathForce.edge_smul,dot_add,dot_mul]
  change (s*speed v i + cov v q i)/speed v i=_
  rw [add_div,mul_div_cancel_right₀ _ (p.positive i).ne']
  rfl

lemma unchanged (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    impact v i (line s v q) = impact v i q := by
  rw [impact_apply,free_center p,ExitLine.line,PathForce.edge_add,PathForce.edge_smul,add_smul,
    impact_apply]
  abel

lemma free_lift (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    liftSq v (line s v q) i = liftSq v q i := by
  apply mul_left_cancel₀ (p.positive i).ne'
  rw [←length p,←length p,unchanged p]

end
end Three.ExitKernel
