module

public import ThreeBody.TiltSides

/-! # Explicit bounded coefficients of the radial force and the torque -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

/-- The divided difference of the two inverse cubes, expressed in
terms of the squared distance difference. -/
def kernel (a b : ℝ) := (a^2 + a*b + b^2) / ((a+b) * a^3 * b^3)

lemma inverse_cubes (ha : 0 < a) (hb : 0 < b) :
    (b^3)⁻¹ - (a^3)⁻¹ = kernel a b * (a^2-b^2) := by
  have := add_pos ha hb
  unfold kernel
  field_simp
  ring

def directPart (M : Masses) (a b : ℝ) :=
  distant M / combined M * (M.m₂ / b^3 + M.m₃ / a^3)

def gPart (M : Masses) (a b r : ℝ) :=
  distant M * r * kernel a b

def torqueCoeff (M : Masses) (e : ℝ) (Q : Bodies E) :=
  gPart M (e*left Q) (e*right Q) (e*radius M Q) *
    (2*(e*radius M Q) * cosine M Q + asymmetry M * (e*‖x Q‖))

def radialCoeff (M : Masses) (e : ℝ) (Q : Bodies E) :=
  directPart M (e*left Q) (e*right Q) - torqueCoeff M e Q * cosine M Q

def recoil (M : Masses) (Q : Bodies E) := mass M / ‖y M Q‖^2

lemma scaled_cubes (M : Masses) (hq : triangle Q) (he : 0 < e) :
    (right Q ^ 3)⁻¹ - (left Q ^ 3)⁻¹ =
      e^3 * (kernel (e*left Q) (e*right Q) *
        (e * ‖x Q‖ * (2*(e*radius M Q) * cosine M Q + asymmetry M * (e*‖x Q‖)))) := by
  obtain ⟨ha,_,hb⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  change 0 < left Q at ha
  change 0 < right Q at hb
  rw [← scaled_diff M hq,← inverse_cubes (mul_pos he ha) (mul_pos he hb)]
  field_simp

lemma force_scale (M : Masses) (hq : triangle Q) (he : 0 < e) :
    Axis.force M Q * ‖y M Q‖ = e^3 * torqueCoeff M e Q * ‖x Q‖ := by
  change distant M / combined M * ((right Q ^ 3)⁻¹ - (left Q ^ 3)⁻¹) * _ = _
  rw [scaled_cubes M hq he,← mu_radius]
  have := combined_pos M
  unfold torqueCoeff gPart
  field_simp

lemma along_scale (M : Masses) (hq : triangle Q) (he : 0 < e) :
    -Axis.along M Q = strength M / ‖x Q‖^3 +
      e^3 * directPart M (e*left Q) (e*right Q) := by
  obtain ⟨ha,_,hb⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have := inner_pos hq
  have := combined_pos M
  change -( -M.G * (combined M * (‖x Q‖^3)⁻¹ +
    M.m₁ / combined M * (M.m₂*(right Q ^ 3)⁻¹ + M.m₃*(left Q ^ 3)⁻¹))) = _
  change 0 < left Q at ha
  change 0 < right Q at hb
  unfold strength directPart distant
  field_simp

lemma torque_eq (M : Masses) (hq : triangle Q) (he : 0 < e) :
    Axis.torque M Q = e^3 * torqueCoeff M e Q * ‖x Q‖^2 * sine M Q := by
  rw [Axis.torque,area_eq_sine M hq]
  linear_combination ‖x Q‖ * sine M Q * force_scale M hq he

end Far

end ThreeBody.Release
