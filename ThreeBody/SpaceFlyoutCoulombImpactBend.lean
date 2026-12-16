module

public import ThreeBody.SpaceFlyoutCoulombImpactCurvature

/-! # Second-order force law including the odd part under reflection -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
lemma bend_exact (hx : 0 < ‖x‖) (hd : ‖d‖=1) (hp : 0 < ‖x+u • d‖) :
    pull (x+u • d)=pull x-u • stretch x d+u^2 • bend x d u := by
  have he : ‖x+u • d‖^2=‖x‖^2+2*⟪x,d⟫*u+u^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hd,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  unfold pull
  rw [smul_add]
  conv_lhs =>
    lhs
    rw [curl_square hp hx he]
  conv_lhs =>
    rhs
    rw [curl_linear hp hx he]
  unfold stretch bend
  module

lemma bend_tendsto (hx : 0 < ‖x‖) (hy : Tendsto X (𝓝[≠] τ) (𝓝 x))
    (hd : Tendsto Y (𝓝[≠] τ) (𝓝 d)) (hu : Tendsto q (𝓝[≠] τ) (𝓝 0)) :
    Tendsto (fun t => bend (X t) (Y t) (q t)) (𝓝[≠] τ) (𝓝 (bend x d 0)) := by
  have hz := (hy.add (hu.smul hd)).norm
  rw [zero_smul,add_zero] at hz
  have hp := (((hy.inner (𝕜 := ℝ) hd).const_mul 2).add hu).div
    (hz.add hy.norm) (by positivity)
  have hm := ((hz.pow 2 |>.const_mul 3).add ((hz.const_mul 2).mul hy.norm)).add (hy.norm.pow 2)
  have hq := ((hp.pow 2).mul (hm.div ((hy.norm.pow 4).mul (hz.pow 3)) (by positivity))).sub
    ((((hp.pow 2).const_sub 1).const_mul 3).div ((hy.norm.pow 5).const_mul 2) (by positivity))
  have hf := hp.neg.mul ((((hz.pow 2).add (hz.mul hy.norm)).add (hy.norm.pow 2)).div
    ((hz.pow 3).mul (hy.norm.pow 3)) (by positivity))
  conv_rhs => rw [bend,zero_smul,add_zero]
  exact (hq.smul hy).add (hf.smul hd)

def oddPart (x d : E) := (5*⟪x,d⟫^3/‖x‖^7-3*⟪x,d⟫/‖x‖^5)/2

lemma bend_inner (hx : 0 < ‖x‖) (hd : ‖d‖=1) :
    ⟪d,bend x d 0⟫=3*oddPart x d := by
  have hq : tilt ‖x‖ ‖x‖ ⟪x,d⟫ 0 = ⟪x,d⟫/‖x‖ := by
    rw [tilt,add_zero,←two_mul]
    field_simp
  rw [bend,zero_smul,add_zero,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hd,real_inner_comm x d,curlQ,curlF,hq,oddPart]
  field_simp
  ring

lemma oddPart_neg (x d : E) : oddPart (-x) d= -oddPart x d := by
  rw [oddPart,oddPart,inner_neg_left,norm_neg]
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
