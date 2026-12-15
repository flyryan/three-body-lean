module

public import ThreeBody.SpaceFlyoutCoulombGradient

/-! # Expansion of the force arm without division by the inner separation -/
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

lemma moment_limit (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun t => moment (X t) (Y t)) l (𝓝 (moment x y)) :=
  Average.cross_cont.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

lemma moment_zero_left (y : E) : moment 0 y = 0 := by
  simpa using moment_scale y y 0

lemma moment_shift (u r : ℝ) (x d y W : E) :
    moment (u • (x-r • d)) y + r • moment d (u • (y-W)) =
      u • (moment x y - r • moment d W) := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

variable (g : Frame M f)

def lever (t : ℝ) := moment (pair (f t)) ((g.u t)⁻¹ • jacobi M f t)

lemma Frame.lever_limit (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) :
    Tendsto (lever g) l (𝓝 (r • moment g.d g.W)) := by
  simpa only [lever,moment_scale] using! moment_limit (g.local_pair hl hr)
    (g.travels.mono_left hl)

lemma Frame.lever_rate (hl : l ≤ atTop) (hr : Tendsto g.model l (𝓝 r)) :
    Tendsto (fun t => g.u t • (lever g t - g.model t • moment g.d g.W))
      l (𝓝 (r • moment g.d g.B)) := by
  have hm := (moment_limit g.matching g.travels).mono_left hl
  have hn := hr.smul ((moment_limit (X:=fun _=>g.d) tendsto_const_nhds g.drift).mono_left hl)
  have hh := hm.add hn
  rw [moment_zero_left,zero_add] at hh
  apply hh.congr'
  filter_upwards with t
  exact moment_shift _ _ _ _ _ _

end Tidal.LongRange

end ThreeBody.Space
