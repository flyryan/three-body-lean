import OpenImpulseFinal

/-! On a free line the impact vector is constant, even when it is zero. -/
namespace Three.OpenDirection
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


lemma center_self (p : Apart v) (i : Edge) : center v v i = 1 :=
  div_self (OpenImpulse.speed_ne p i)

lemma along (p : Apart v) (q : Point) (i : Edge) (s : ℝ) :
    center v (ExitLine.line s v q) i = s + center v q i := by
  change moment v i (s • v + q) = _
  rw [map_add,map_smul,smul_eq_mul]
  change s * center v v i + center v q i = _
  rw [center_self p,mul_one]

lemma zero_impact (p : Apart v) (i : Edge) : impact v i v = 0 := by
  rw [impact_apply,center_self p,one_smul,sub_self]

lemma along_impact (p : Apart v) (q : Point) (i : Edge) (s : ℝ) :
    impact v i (ExitLine.line s v q) = impact v i q := by
  rw [ExitLine.line,map_add,map_smul,zero_impact p,smul_zero,zero_add]

lemma forwardR (v q : Point) (i : Edge) :
    rateR v q i v = center v q i / size v q i := by
  rw [rateR_apply,dot_comm,center,cov]

lemma scalar (r c : ℝ) (h : r ≠ 0) (k : r+c ≠ 0) :
    -((r*(r+c))⁻¹^2) * ((2*r+c)*(c/r)+r*1) = -(r⁻¹^3) := by
  field_simp
  ring

lemma forwardB (p : Apart v) (h : Ahead v q) (i : Edge) :
    rateB v q i v = -((size v q i)⁻¹^3) := by
  simp only [rateB,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,forwardR]
  change _ * (_ + _ * center v v i) = _
  rw [center_self p]
  exact scalar _ _ (h.pos p i).ne' (add_pos (h.pos p i) (h i)).ne'

end
end Three.OpenDirection
