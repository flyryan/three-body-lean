module

public import ThreeBody.SpaceFlyoutWaveOrbit

/-! # Reading the physical coordinates on the regularized clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Tilt Tidal.RadialPhase

def transport (f : ℝ → Triple3) (α : ℝ → ℝ) (e : ℝ) : Orbit where
  x s := xy (pair (f (α s)))
  u s := xy (pair (deriv f (α s)))
  y s := xy (jacobi mass f (α s))
  v s := xy (deriv (jacobi mass f) (α s))
  h s := instant mass e f (α s)

lemma clock_rate {F : ℝ → ℂ} (hd : HasDerivAt F z (α s))
    (ha : HasDerivAt α r s) :
    HasDerivAt (fun t => F (α t)) ((r:ℂ)*z) s := by
  rw [← Complex.real_smul]
  exact hd.scomp s ha

lemma norm_rate {F : ℝ → ℂ} (hd : HasDerivAt F ((r:ℂ)*z) s)
    (hn : 0 < ‖F s‖) :
    HasDerivAt (fun t => ‖F t‖) (r*((conj (F s)*z).re/‖F s‖)) s := by
  have h := real_rate ((conj_rate hd).mul hd)
  have hsq : ∀ u : ℂ, (conj u*u).re = ‖u‖^2 := by
    intro u; rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [Pi.mul_apply,hsq] at h
  have hu := h.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hu
  convert! hu using 1
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

namespace Bridge
variable (g : Chosen p k D f) (H : Slow.Ray g.leg α)
include H

lemma inner (hs : 0 ≤ s) : (transport f α e).r s = lengthAt f (α s) :=
  xy_norm (pair_planar (plane_preserved g.run flat (flat_velocity _ _) (g.future (H.nonneg hs))))

lemma outer (hs : 0 ≤ s) : (transport f α e).R s = Detection.rho mass f (α s) :=
  xy_norm (flat_outer (plane_preserved g.run flat (flat_velocity _ _) (g.future (H.nonneg hs))))

lemma ratio (hs : 0 ≤ s) : (transport f α e).J s = radialSpeed mass f (α s) := by
  have h := flat_outer (plane_preserved g.run flat (flat_velocity _ _) (g.future (H.nonneg hs)))
  rw [Orbit.J,outer g H hs]
  exact congrArg (· / Detection.rho mass f (α s)) (xy_dot h _)

omit H in
lemma area : (transport f α e).j s = signed f (α s) := by
  change (conj (xy _) * xy _).im = _
  rw [xy_det]
  rfl

lemma far (hs : 0 ≤ s) : 500+24/100*p*s ≤ (transport f α e).R s := by
  rw [outer g H hs]
  have ha := (Slow.of_chosen g).forward H hs
  have hd := g.room (H.nonneg hs)
  unfold BoundedPair.clearance at hd
  have hb := mul_le_mul (Tilt.Kick.fast_pace g.fast) ha (by positivity)
    (by linarith [Tilt.Kick.fast_pace g.fast,g.fast])
  nlinarith [mul_nonneg (show 0 ≤ p by linarith [g.fast]) hs]

end Bridge

end Tidal.Shooting.Wave

end ThreeBody.Space
