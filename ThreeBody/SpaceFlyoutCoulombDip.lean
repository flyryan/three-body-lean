module

public import ThreeBody.SpaceFlyoutCoulombAxis

/-! # Next-order projection for an orthogonal asymptote -/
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

def recoil := -(shift M g.W*drop g)/2
def dip (x : ℝ) := drop g*x+bias M*x^2

lemma Frame.dip_limit (hr : Tendsto g.model l (𝓝 r)) :
    Tendsto (fun t => dip g (g.model t)) l (𝓝 (dip g r)) :=
  (hr.const_mul _).add ((hr.pow 2).const_mul _)

lemma Frame.faster (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t*(projection M (f t)-dip g (g.model t)))
      l (𝓝 (recoil g*r)) := by
  have h₁ := ((g.travels.inner (𝕜:=ℝ) (g.axis_error ho)).mono_left hl)
  have h₂ := ((g.normal_offset ho).mono_left hl).mul (g.local_length hl hr)
  have h₃ := ((((g.local_length hl hr).add hr).const_mul (bias M)).const_add (drop g)).mul
    (g.radius_match.mono_left hl)
  have he := (h₁.add h₂).add h₃
  rw [inner_zero_right,zero_add,mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards [(g.top.eventually (eventually_gt_atTop (0:ℝ))).filter_mono hl] with t ht
  rw [real_inner_smul_left,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    dip,projection]
  change _ = g.u t*(⟪jacobi M f t,pair (f t)⟫+bias M*lengthAt f t^2-_)
  field_simp
  ring

lemma Frame.dip_leading (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => projection M (f t)) l (𝓝 (dip g r)) := by
  have hs := ((g.top.mono_left hl).inv_tendsto_atTop).mul (g.faster hl hr ho)
  have he := hs.add (g.dip_limit hr)
  rw [zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [(g.top.eventually (eventually_gt_atTop (0:ℝ))).filter_mono hl] with t ht
  rw [Pi.inv_apply,inv_mul_cancel_left₀ ht.ne',sub_add_cancel]

end Tidal.LongRange

end ThreeBody.Space
