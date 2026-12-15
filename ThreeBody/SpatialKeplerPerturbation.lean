module

public import ThreeBody.SpatialKeplerElements
public import ThreeBody.SpatialKeplerRates
public import ThreeBody.SpatialKeplerAxes

/-! # Integrable disturbances of the lifted harmonic motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable (h : Departure M f)
include h

lemma Departure.rateK : Decay 3 (perturb driftK M f) := by
  have hg := (h.velocities.inner h.tide).neg.mul h.scales.2
  change Decay 3 (fun t => perturb driftK M f t)
  simpa only [perturb,driftK,energyRoot,div_eq_mul_inv,innerVel,innerPos,external,
    Nat.zero_add,Nat.add_zero]
    using hg

lemma Departure.relative_rate :
    Decay 3 (fun t => perturb driftK M f t / energyRoot M f t) := by
  simpa only [div_eq_mul_inv] using h.rateK.mul h.scales.2

lemma Departure.rateC : Decay 3 (perturb driftC M f) := by
  exact (((h.positions.inner h.tide).div_const (gm M)).neg.smul h.velocities).sub
    (((h.positions.inner h.velocities).div_const (gm M)).smul h.tide)

lemma Departure.rateS : Decay 3 (perturb driftS M f) :=
  (h.relative_rate.smul h.bounded.2.1).add
    (((h.scales.1.mul h.positions.norm).div_const (gm M)).smul h.tide)

lemma Departure.rateQ : Decay 3 (perturb driftQ M f) :=
  (h.relative_rate.mul h.bounded.2.2.1).add
    ((h.scales.1.div_const (gm M)).mul (h.positions.inner h.tide))

lemma Departure.rateD : Decay 3 (perturb driftD M f) :=
  ((((h.scales.1.const_mul (-2)).mul h.rateK).mul h.positions.norm).div_const (gm M))

lemma Departure.directions :
    Oscillator (firstAxis M f) (secondAxis M f) (angularRate M f) := by
  refine ⟨h.bounded.1,h.bounded.2.1,_,_,h.rateC,h.rateS,?_⟩
  filter_upwards [h.equations,h.states] with t ht hs
  exact ⟨cos_rate hs ht.1 ht.2,sin_rate hs ht.1 ht.2⟩

lemma Departure.scalar_rate :
    ∀ᶠ t in atTop, HasDerivAt (firstLift M f)
        (angularRate M f t - clock M f t + perturb driftQ M f t) t :=
  (h.equations.and h.states).mono fun _ ht => eccS_rate ht.2 ht.1.1 ht.1.2

lemma Departure.lifts :
    Oscillator (firstLift M f) (secondLift M f) (angularRate M f) := by
  refine ⟨h.bounded.2.2.1,h.bounded.2.2.2,_,_,h.rateQ,h.rateD,?_⟩
  filter_upwards [h.equations,h.states,h.scalar_rate] with t ht hs hr
  have hq : angularRate M f t - clock M f t = angularRate M f t * secondLift M f t :=
    eccS_identity hs
  rw [hq] at hr
  exact ⟨hr,eccC_rate hs ht.1 ht.2⟩

end Tidal.Scattering

end ThreeBody.Space
