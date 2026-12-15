module

public import ThreeBody.SpatialKeplerPerturbation
public import ThreeBody.SpatialKeplerEllipse

/-! # Limiting axes after compensation by the mean anomaly -/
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

def anomaly (M : Masses) (f : ℝ → Triple3) (K t : ℝ) :=
  K^3/gm M * t + firstLift M f t

/-- A Kepler eccentric anomaly up to an error that will be removed by
inverting the limiting mean-anomaly map. -/
structure Aligned (M : Masses) (f : ℝ → Triple3) (K : ℝ) (L : Ellipse) : Prop where
  pace : 0 < K
  speed : Tracks 3 (energyRoot M f) (fun _ => K)
  spatial : Axes (firstAxis M f) (secondAxis M f) (anomaly M f K) L.first L.second
  scalar : Axes (firstLift M f) (secondLift M f) (anomaly M f K) L.p L.q

theorem Departure.alignment (h : Departure M f) :
    ∃ K : ℝ, ∃ L : Ellipse, Aligned M f K L := by
  obtain ⟨K,hK,hk,hν⟩ := h.frequencies
  let e := fun t => perturb driftQ M f t - (clock M f t - K^3/gm M)
  have he : Decay 3 e := h.rateQ.sub hν.error
  have hz : ∀ᶠ t in atTop,
      HasDerivAt (anomaly M f K) (angularRate M f t + e t) t := by
    filter_upwards [h.scalar_rate] with t ht
    convert! ((hasDerivAt_id' t).const_mul (K^3/gm M)).add ht using 1
    unfold e
    ring
  obtain ⟨A,B,ha⟩ := h.directions.axes he hz
  obtain ⟨p,q,hb⟩ := h.lifts.axes he hz
  let L : Ellipse := ⟨A,B,p,q,paired_frame h.frame ha hb,paired_regular hb h.ecc_bound⟩
  exact ⟨K,L,hK,hk,ha,hb⟩

end Tidal.Scattering

end ThreeBody.Space
