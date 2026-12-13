module

public import ThreeBody.RayGravity

/-! # A positive identity for the transverse comparison at every spacing -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

def numerator (M : Masses) (x : ℝ) :=
  J M x * (B M x ^ 2 + B M x * dW M x - W M x * dB M x) +
    2 * A M x * B M x * W M x + 2 * C M * W M x ^ 2

set_option maxHeartbeats 5000000 in
/-- No restriction on how different the three masses can be. -/
theorem factor (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) :
    numerator M x =
      6 * M.G^2 * (x^2-x+2) * J M x ^ 2 / (x^3*(1-x)^3) := by
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  unfold numerator dW dB B W load g J A C
  field_simp
  ring

theorem numerator_pos (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < numerator M x := by
  rw [factor M hx]
  have hh : 0 < x^2-x+2 := by linarith only [sq_nonneg (x-1/2)]
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  have := M.grav
  have := J_pos M x
  positivity

end ThreeBody.Release.Cut
