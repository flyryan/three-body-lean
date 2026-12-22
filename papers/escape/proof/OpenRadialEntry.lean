import OpenTiltFinal

/-! The transverse derivative on the radial edge retains a factor of one half. -/
namespace Three.OpenRadial
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


structure Shape (v q : Point) : Prop where
  both : ∀ i : Edge, i≠.z → impact v i q ≠ 0
  axial : impact v .z q = 0

lemma Shape.shift (a : Shape v q) (p : Apart v) (s : ℝ) :
    Shape v (ExitLine.line s v q) := by
  constructor
  · intro i h
    rw [along_impact p]
    exact a.both i h
  exact (along_impact p q .z s).trans a.axial

def last (v q : Point) (i : Edge) : VectorRead :=
  if i=.z then
    (2:ℝ)⁻¹ • impact v i - (moment v i).smulRight (edgeAt v i)
  else tall v q i

def row (v q : Point) (i : Edge) (Y : Point) :=
  ExitImpulse.tilt v q i • bend v q i Y + (size v q i)⁻¹^3 • short v q i Y +
    (center v q i*(size v q i)⁻¹^3) • last v q i Y

lemma scalar (r : ℝ) (h : r≠0) :
    (r*(r+r))⁻¹ = r*r⁻¹^3*(2:ℝ)⁻¹ := by
  rw [←two_mul]
  field_simp

lemma last_apply (v q : Point) (Y : Point) :
    last v q .z Y = (2:ℝ)⁻¹ • impact v .z Y - center v Y .z • edgeAt v .z := by
  rw [last,ite_eq_left rfl]
  rfl

lemma rate (p : Apart v) (e : Ahead v q) (a : Shape v q) (Y : Point) :
    rateR v q .z Y = center v Y .z := by
  have h : radial v q .z Y=0 := by rw [radial_apply,a.axial,zero_dot,zero_div]
  change (size v q .z)⁻¹ * (center v q .z * center v Y .z + radial v q .z Y)=_
  rw [h,add_zero,OpenHeights.equal p e a.axial,inv_mul_cancel_left₀ (e .z).ne']

end
end Three.OpenRadial
