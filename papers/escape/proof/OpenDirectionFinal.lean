import OpenDirectionAxis

/-! The primitive differentiates to the full Newtonian acceleration on every outgoing line. -/
namespace Three.OpenDirection
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


lemma forward (p : Apart v) (h : Ahead v q) (i : Edge) :
    diff v q i v = -((size v q i)⁻¹^3 • edgeAt q i) := by
  simp only [diff,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    smul_eq_mul,zero_impact p,smul_zero,zero_add,forwardR,forwardB p h,impact_apply]
  funext j
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma weight (p : Apart v) (q : Point) (i : Edge) :
    invCube v i * (size v q i)⁻¹^3 = invCube q i := by
  rw [invCube,invCube,size,←mul_pow,←mul_inv,mul_div_cancel₀ _ (p i)]

lemma coordinate (p : Apart v) (h : Ahead v q) (m : Data) (g : ℝ) (i : Edge) (t : Idx) :
    act m v g i (diff v q i v) t =
      -(g*PathForce.coeff m i t*PathForce.component q i t) := by
  rw [forward p h, map_neg, map_smul]
  change -((size v q i)⁻¹^3*(g*invCube v i*PathForce.coeff m i t*edgeAt q i (PathForce.axis t))) =
    -(g*PathForce.coeff m i t*(invCube q i*edgeAt q i (PathForce.axis t)))
  rw [←weight p q i]
  ring

theorem force (p : Apart v) (h : Ahead v q) (m : Data) (g : ℝ) :
    DU m v g q v = g • PathForce.A m q := by
  funext t
  simp only [DU,tri,LinearMap.add_apply,LinearMap.comp_apply,Pi.add_apply,coordinate p h,
    PathForce.A,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.OpenDirection
