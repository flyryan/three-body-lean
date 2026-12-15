module

public import ThreeBody.SpaceFlyoutSlopeConserve

/-! # Transverse steering and the exact mass-weighted angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Layout

variable (A : Layout M)

def side : E := !₂[-(4/5),3/5,0]

lemma side_norm : ‖side‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [side,norm3]

def lever := outerMass M*A.R

lemma lever_pos : 0 < A.lever := mul_pos (outer_pos M) A.hR

def steer (x y : ℝ) : E := (x/A.lever) • side + (y/A.lever) • pole

lemma steer_bias (h : |s|+|t| ≤ A.lever*(A.b/100)) : A.Bias (A.steer s t) := by
  constructor
  · simp [steer,inner_add_right,real_inner_smul_right,
      show ⟪axis,side⟫ = 0 by norm_num [axis,side,dot3],
      show ⟪axis,pole⟫ = 0 by simp [axis,pole,dot3]]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,side_norm,pole_norm,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,abs_div,abs_div,abs_of_pos A.lever_pos,←add_div,div_le_iff₀ A.lever_pos]
  exact h.trans (by rw [mul_comm])

lemma steer_volume (p s t : ℝ) (ξ : ℂ) :
    volume M A.points (A.launch p (A.steer s t) ξ) = A.a*A.R*(4/5)*(t/A.lever) := by
  rw [A.volume_eq];simp [steer,side,pole]

lemma inner_turn (p : ℝ) (H : E) (ξ : ℂ) :
    spin A.points (A.launch p H ξ) = !₂[0,-ξ.im,ξ.re] := by
  have ha := A.ha.ne'
  rw [spin,A.x0,A.u0,transverse]
  ext i
  fin_cases i <;> simp [moment,crossPlane,base] <;> field_simp

lemma outer_turn (p s t : ℝ) (ξ : ℂ) :
    outerMass M • moment (Flyout.offset M A.points) (Flyout.offset M (A.launch p (A.steer s t) ξ)) =
      s • pole - t • side := by
  rw [A.y0,A.v0]
  have hm := outer_pos M
  have hr := A.hR
  ext i
  fin_cases i <;> simp [moment,steer,axis,side,pole,lever] <;> field_simp; ring

lemma total_eq (p s t : ℝ) (ξ : ℂ) :
    total M A.points (A.launch p (A.steer s t) ξ) =
      (-(4/5)*innerMass M*ξ.im) • axis +
      (-(3/5)*innerMass M*ξ.im-t) • side +
      (innerMass M*ξ.re+s) • pole := by
  rw [total,A.inner_turn,A.outer_turn]
  ext i
  fin_cases i <;> simp [axis,side,pole] <;> ring

lemma frame_norm (x y z : ℝ) :
    ‖x • axis + y • side + z • pole‖^2 = x^2 + y^2 + z^2 := by
  rw [norm3]
  simp [axis,side,pole]
  ring

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
