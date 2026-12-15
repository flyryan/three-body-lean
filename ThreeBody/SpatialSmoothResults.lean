module

public import ThreeBody.SpatialSmoothPhysical

/-! # Sensitivity at fixed speed and at fixed total energy -/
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

/-- Sensitivity of the limiting signed spin and of the physical distances.
Every conclusion refers to the same launch parameter and passage indices. -/
structure Sensitivity : Prop where
  classification : H.Diagram
  regular : ∀ {k : ℝ}, |k| < 1/100 →
    HasStrictDerivAt (finalSpin φ) (deriv (finalSpin φ) k) k ∧
    ContinuousAt (deriv (finalSpin φ)) k ∧
    159/160 ≤ deriv (finalSpin φ) k ∧ deriv (finalSpin φ) k ≤ 161/160
  distances : PhysicalLaw H
  profile : ∃ c > 0,
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop (𝓝 c) ∧
    ∀ {a : ℝ} {u : ℕ → ℝ} (G : ∀ n, Sweep (φ (u n)) (u n)),
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(u n-H.tuned)) atTop (𝓝 a) →
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^4 * lengthAt (G n).f ((G n).date n))
        atTop (𝓝 (((a-c)*response H)^2/4))

theorem sensitivity (hv : ∀ {k : ℝ}, |k| < 1/100 → ContDiffAt ℝ 1 φ k) :
    Sensitivity H :=
  ⟨H.classification,fun hk => ⟨derivative H hk (hv hk),continuous_slope H hk (hv hk),
    positive_response H hk (hv hk)⟩,physical H (hv H.aims.small),scaling H (hv H.aims.small)⟩

theorem fixed_speed (hp : 1 ≤ p) : Sensitivity (Curve.constant hp) :=
  sensitivity _ (fun _ => contDiffAt_const)

theorem fixed_energy {e : ℝ} (he : -(2/3) ≤ e) :
    Sensitivity (Curve.level he) ∧
      ∀ k, |k| ≤ 1/100 → mass.energyOf Tilt.initial (Tilt.velocity (Tilt.adjust e k) k) = e :=
  ⟨sensitivity _ (energy_rule he), (Curve.fixed_energy he).2⟩

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
