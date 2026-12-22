import ExitImpulseFinal

/-! The velocity input kills the differential of the inverse impact. -/
namespace Three.ExitDirection
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma axial_center (p : Scalene v) (i : Edge) : center v v i=1 :=
  div_self (p.positive i).ne'

lemma axial_radial (p : Scalene v) (q : Point) (i : Edge) :
    radial v q i v=0 := by
  rw [radial_apply,dot_comm,perp p,zero_div]

lemma station (p : Scalene v) (q : Point) (i : Edge) :
    bend v q i v=0 := axial p q (one_smul ℝ (edgeAt v i)).symm

lemma forward (p : Scalene v) (q : Point) (i : Edge) :
    ExitImpulse.diff v q i v= -((size v q i)⁻¹^3 • edgeAt q i) := by
  rw [ExitImpulse.diff,station p,smul_zero,zero_add,short_apply,tall_apply,axial_center p,
    axial_radial p,one_smul,one_smul,zero_smul,sub_zero,zero_smul,zero_sub,impact_apply]
  funext j
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma weight (p : Scalene v) (q : Point) (i : Edge) :
    invCube v i * (size v q i)⁻¹^3 = invCube q i := by
  have n:=p.apart i
  rw [invCube,invCube,size,←mul_pow,←mul_inv,mul_div_cancel₀ _ n]

lemma coordinate (p : Scalene v) (m : Data) (g : ℝ) (q : Point) (i : Edge) (t : Idx) :
    act m v g i (ExitImpulse.diff v q i v) t =
      -(g*PathForce.coeff m i t*PathForce.component q i t) := by
  rw [forward p, map_neg, map_smul]
  change -((size v q i)⁻¹^3*(g*invCube v i*PathForce.coeff m i t*edgeAt q i (PathForce.axis t))) =
    -(g*PathForce.coeff m i t*(invCube q i*edgeAt q i (PathForce.axis t)))
  rw [←weight p q i]
  ring

theorem force (p : Scalene v) (m : Data) (g : ℝ) (q : Point) :
    DU m v g q v=g • PathForce.A m q := by
  rw [ExitImpulse.value]
  funext t
  simp only [tri,Pi.add_apply,coordinate p,PathForce.A,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.ExitDirection
