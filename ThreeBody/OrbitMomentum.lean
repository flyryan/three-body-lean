module

public import ThreeBody.TiltSwitch

/-! # The two Jacobi vectors carry equal and opposite physical angular momentum -/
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

lemma outer_spin (hq : triangle Q) (hs : ∀ u w, M.angular Q V u w = 0) :
    ‖y M Q‖^2 * ‖y M V‖^2 - ⟪y M V,y M Q⟫^2 = mass M ^2 * impulse M Q V ^ 2 := by
  obtain ⟨A,B,C,hv,hw⟩ := resolved hq hs
  rw [eq_sub_of_add_eq (impulse_sq hq hs),hv,hw,norm_add_sq_real,norm_add_sq_real]
  simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq,real_inner_comm (y M Q) (x Q)]
  ring

lemma projection_side (M : Masses) (hq : triangle Q) {U : E}
    (hu : combined M • (Q.1-U) = y M Q + (b * combined M) • x Q) :
    ⟪U-Q.1,y M Q⟫ = -‖y M Q‖ * (radius M Q + b*‖x Q‖*cosine M Q) := by
  have hh := congrArg (fun z : E => ⟪z,y M Q⟫) hu
  simp only [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,dot_eq M hq,
    ← mu_radius] at hh
  rw [← neg_sub,inner_neg_left,← mu_radius]
  apply mul_left_cancel₀ (combined_pos M).ne'
  linear_combination -hh

def scaleSpin (M : Masses) := mass M / combined M ^ 2
def outward (M : Masses) (e : ℝ) (Q V : Bodies E) :=
  e / combined M * (⟪y M V,y M Q⟫ / ‖y M Q‖)

def outerField (M : Masses) (A B r z c : ℝ) :=
  -(M.G * M.total) / combined M *
  (M.m₂ * (r+shareL M*z*c) / A^3 + M.m₃ * (r+shareR M*z*c) / B^3)

def centrifugal (M : Masses) (e r H : ℝ) := scaleSpin M ^ 2 * e * H ^ 2 / r ^ 3

lemma outer_field (M : Masses) (hq : triangle Q) (he : 0 < e) :
    e / combined M * (⟪y M (M.accel Q),y M Q⟫ / ‖y M Q‖) =
    e^3 * outerField M (e*left Q) (e*right Q) (e*radius M Q) (e*‖x Q‖) (cosine M Q) := by
  have hy := outer_pos M hq
  have hm := combined_pos M
  obtain ⟨ha,_,hb⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  change 0 < ‖Q.2.1-Q.1‖ at ha
  change 0 < ‖Q.2.2-Q.1‖ at hb
  rw [acceleration]
  simp only [inner_add_left,real_inner_smul_left,pull,projection_side M hq (jacobi_left M Q),
    projection_side M hq (jacobi_right M Q),outerField,left,right]
  field_simp
  ring

end Far

end ThreeBody.Release
