module

public import ThreeBody.SpatialSmoothParabola

/-! # The same constant for the limiting distance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open BoundedPair (lengthAt)
variable (H : Curve φ)
include H

/-- First let the physical time tend to infinity for each chosen launch.
The leading quadratic coefficient agrees with the moving-pass theorem. -/
theorem late_ratio (hv : ContDiffAt ℝ 1 φ H.tuned)
    {ι : Type} {l : Filter ι} {u : ι → ℝ} (hu : Tendsto u l (𝓝[≠] H.tuned))
    (G : ∀ i, Sweep (φ (u i)) (u i)) :
    Tendsto (fun i => liminf (lengthAt (G i).f) atTop / (u i-H.tuned)^2)
      l (𝓝 ((deriv (finalSpin φ) H.tuned)^2/4)) := by
  have hd := derivative H H.aims.small hv
  have hz : finalSpin φ H.tuned = 0 := H.result.2
  have hj := hd.hasDerivAt.continuousAt.tendsto.comp
    (hu.mono_right nhdsWithin_le_nhds)
  rw [hz] at hj
  have hs := (strict.mp hd).comp ((of_fixed _).comp hu)
  have ha : Tendsto (fun i => (u i-H.tuned)⁻¹ * finalSpin φ (u i)) l
      (𝓝 (deriv (finalSpin φ) H.tuned)) := by
    simpa only [Function.comp_def,quot,smul_eq_mul,hz,sub_zero] using hs
  choose h _ hh using fun i => (G i).minima_law.2.2
  have hc := weighted (l:=l) (h:=h) (j:=fun i => finalSpin φ (u i))
    (r:=fun i => liminf (lengthAt (G i).f) atTop) (a:=fun i => (u i-H.tuned)⁻¹)
    (Eventually.of_forall hh) hj ha
  simpa only [inv_pow,inv_mul_eq_div] using hc

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
