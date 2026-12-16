module

public import ThreeBody.SpatialLongMatchBound
public import ThreeBody.SpatialLongMatchPhysical
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxControls

/-! # Two mass ambiguities with exact thresholds for measurement error -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Resolution
open Program Program.ProofBox

/-- For either sign of the mass contrast, gravity and the short
time to first collision remain free. Each example has a critical
noise constant independent of these choices. -/
theorem sharp_examples (side : Bool) :
    ∃ c d₀ : ℝ, reached (10^15) (lastFloor side) c ∧
      reached (10^15) (nextFloor side) d₀ ∧
      ∀ G : ℝ, 0<G → ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Ranges side M N ∧
        499/1000 < |share M-share N| ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f',
          Witness side M N Q V Q' V' f f' t ∧
          Tendsto (fun s => (inertiaAt M f s-inertiaAt N f' s)/(s-t)^8) (𝓝[≠] t) (𝓝 c) ∧
          term (chart (inertiaAt M f) t) 26-term (chart (inertiaAt N f') t) 26=d₀ ∧
          Boundary side (inertiaAt M f) (inertiaAt N f') t c (share M) (share N) := by
  obtain ⟨x,h,he⟩ := both side
  refine ⟨terminal x,nextGap x,h.separation,he,?_⟩
  intro G hG
  obtain ⟨M,_,_,hM,u₀,h₁⟩ := h.possibleA.provide hG
  obtain ⟨N,_,_,hN,v₀,h₂⟩ := h.possibleB.provide hG
  have hm := h.mass_ranges u₀ v₀
  refine ⟨M,N,hM,hN,hm,difference hm,?_⟩
  filter_upwards [h₁,h₂] with t ht ht'
  obtain ⟨_,_,_,_,j⟩ := ht
  obtain ⟨_,_,_,_,l⟩ := ht'
  exact ⟨_,_,_,_,_,_,h.witness j l,leading_limit j l h,delta26 j l,actual j l h he⟩

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
