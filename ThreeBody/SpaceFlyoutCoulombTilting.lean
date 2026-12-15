module

public import ThreeBody.SpaceFlyoutCoulombArm

/-! # Bilinear combinations for two orders of transverse torque -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

lemma scale_rise {p q k : ℝ → ℝ}
    (hp : Tendsto (fun t => k t*(p t-q t)) l (𝓝 b))
    (hx : Tendsto X l (𝓝 x)) (hq : Tendsto q l (𝓝 a))
    (hd : Tendsto (fun t => k t • (X t-Y t)) l (𝓝 d)) :
    Tendsto (fun t => k t • (p t • X t-q t • Y t)) l (𝓝 (b • x+a • d)) := by
  apply ((hp.smul hx).add (hq.smul hd)).congr'
  filter_upwards with t
  module

variable (g : Frame M f)

def driftArm (t : ℝ) := (2*M.G*M.m₁*kernelFactor (f t) (g.u t)) • lever g t

def mainArm := (2*M.G*M.m₁*(3/(2*‖g.W‖^5))) • moment g.d g.W

def nextArm :=
  (2*M.G*M.m₁*(-15*⟪g.W,g.B⟫/(2*‖g.W‖^7))) • moment g.d g.W +
  (2*M.G*M.m₁*(3/(2*‖g.W‖^5))) • moment g.d g.B

lemma Frame.arm_base (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) :
    Tendsto (driftArm g) l (𝓝 (r • mainArm g)) := by
  unfold mainArm
  rw [smul_comm]
  exact ((g.factor_limit.mono_left hl).const_mul _).smul (g.lever_limit hl hr)

lemma Frame.arm_next (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r))
    (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t • (driftArm g t-g.model t • mainArm g)) l
      (𝓝 (r • nextArm g)) := by
  have hk : Tendsto (fun t => g.u t*(2*M.G*M.m₁*kernelFactor (f t) (g.u t)-
      2*M.G*M.m₁*(3/(2*‖g.W‖^5)))) l
      (𝓝 (2*M.G*M.m₁*(-15*⟪g.W,g.B⟫/(2*‖g.W‖^7)))) := by
    apply ((g.factor_expansion hl hr ho).const_mul _).congr'
    filter_upwards with t
    ring
  have hm := scale_rise hk (g.lever_limit hl hr) tendsto_const_nhds (g.lever_rate hl hr)
  unfold nextArm
  rw [smul_add,smul_comm r,smul_comm r]
  apply hm.congr'
  filter_upwards with t
  unfold driftArm mainArm
  rw [smul_comm (g.model t)]

end Tidal.LongRange

end ThreeBody.Space
