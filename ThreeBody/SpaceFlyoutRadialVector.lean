module

public import ThreeBody.SpaceFlyoutRadialObservations

/-! # Vector identities for the direction of a possibly colliding binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
/-- The dimensionless Laplace–Runge–Lenz vector at nonzero separation. -/
def vector (k : ℝ) (x y : E) := (‖y‖^2/k - 1/‖x‖) • x - (⟪x,y⟫/k) • y

def reaction (k : ℝ) (x y w : E) :=
  (2*⟪y,w⟫/k) • x - (⟪x,w⟫/k) • y - (⟪x,y⟫/k) • w

lemma vector_rate {u v : ℝ → E} (hk : 0 < k) (hx : 0 < ‖u t‖)
    (hu : HasDerivAt u (v t) t) (hv : HasDerivAt v (w-k • pull (u t)) t) :
    HasDerivAt (fun a => vector k (u a) (v a)) (reaction k (u t) (v t) w) t := by
  have hc := ((hv.norm_sq.div_const k).sub
    ((hasDerivAt_const t (1:ℝ)).div (radial_rate hx hu) hx.ne')).smul hu
  have hd := ((hu.inner ℝ hv).div_const k).smul hv
  convert! hc.sub hd using 1
  ext i
  simp only [reaction,pull,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    Pi.sub_apply,Pi.div_apply,real_inner_comm (v t) (u t),PiLp.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

lemma vector_norm (hk : 0 < k) (hx : 0 < ‖x‖) (y : E) :
    ‖vector k x y‖^2 = 1 + 2*(‖y‖^2/2-k/‖x‖)*‖moment x y‖^2/k^2 := by
  rw [vector,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,moment_norm]
  field_simp
  ring

lemma vector_ray (hk : 0 < k) (x y : E) :
    ‖vector k x y + unitEdge x‖ = ‖y‖*‖moment x y‖/k := by
  have he : vector k x y + unitEdge x = (‖y‖^2/k) • x - (⟪x,y⟫/k) • y := by
    rw [vector,unitEdge,sub_smul,one_div]
    abel
  rw [he]
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    div_pow,div_pow,div_pow,mul_pow,moment_norm]
  ring

lemma reaction_bound (hk : 0 < k) (x y w : E) :
    ‖reaction k x y w‖ ≤ (4/k) * (‖x‖ * ‖y‖) * ‖w‖ := by
  rw [reaction]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hk,abs_of_pos (two_pos : (0:ℝ)<2)]
  have h₁ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y w) (norm_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x w) (norm_nonneg y)
  have h₃ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) (norm_nonneg w)
  field_simp
  linarith only [h₁,h₂,h₃]

end RadialPhase
end Tidal

end ThreeBody.Space
