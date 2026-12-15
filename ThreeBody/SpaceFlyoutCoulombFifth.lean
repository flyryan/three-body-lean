module

public import ThreeBody.SpaceFlyoutCoulombTilting

/-! # Perpendicular tidal torque through degree five in reciprocal time -/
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

variable (g : Frame M f)

def modeWeight (r : ℝ) := dip g r*r

def transverse (r : ℝ) := modeWeight g r • mainArm g

def fifth (r : ℝ) := (recoil g*r^2) • mainArm g + modeWeight g r • nextArm g

lemma Frame.fourth_power (ht : t ∈ g.D) (hp : 0 < separation (f t)) (hu : 0 < g.u t) :
    g.u t^4 • deriv (BoundedPair.turn f) t = projection M (f t) • driftArm g t := by
  rw [(BoundedPair.turn_rate g.law ht hp).deriv,show g.u t^4=g.u t*(g.u t^3) by ring,
    ←smul_smul,torque_scaled M hu hp,smul_smul,driftArm,smul_smul]
  change (_:ℝ) • lever g t = _
  congr 1
  field_simp

lemma Frame.fifth_rate (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t • (g.u t^4 • deriv (BoundedPair.turn f) t -
        transverse g (g.model t))) l (𝓝 (fifth g r)) := by
  have hs := scale_rise (g.faster hl hr ho) (g.arm_base hl hr)
    (g.dip_limit hr) (g.arm_next hl hr ho)
  rw [smul_smul,smul_smul (dip g r),mul_assoc,←sq] at hs
  apply hs.congr'
  filter_upwards [((g.top.mono_left hl).eventually (eventually_gt_atTop (0:ℝ))),
    (Average.apart g.tail.outcome).filter_mono hl] with t hu ht
  rw [g.fourth_power ht.1 ht.2 hu,smul_smul (dip g _)]
  rfl

theorem Frame.torque_refined (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t • (g.u t^4 • deriv (BoundedPair.turn f) t-
      transverse g (g.model t))-fifth g (g.model t)) atTop (𝓝 0) := by
  apply along g.compact
  intro l hl r hr
  have hh : Tendsto (fun t => fifth g (g.model t)) l (𝓝 (fifth g r)) :=
    (((hr.pow 2).const_mul _).smul_const _).add (((g.dip_limit hr).mul hr).smul_const _)
  simpa only [sub_self] using (g.fifth_rate hl hr ho).sub hh

end Tidal.LongRange

end ThreeBody.Space
