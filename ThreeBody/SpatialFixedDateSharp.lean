module

public import ThreeBody.SpatialFixedDateDuo
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeControls

/-! # Two sharp thresholds with any prescribed time to first contact -/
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


namespace Dates
open Resolution Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

open Program.ProofBox.Cluster

/-- For every given gravity the same three unequal masses work for all
positive observation times. The two initial states may depend on the time. -/
theorem rising (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Slope.Ratios M ∧
      ∀ s : ℝ, 0<s → ∃ Q V Q' V' f g, Duo 18 true M Q V Q' V' f g s := by
  obtain ⟨M,hg,hr,hw⟩ := Slope.exactly_nineteen G hG
  obtain ⟨t,Q,V,Q',V',f,g,j,hb,_,_⟩ := hw.exists
  have a := j.first
  have b := j.second
  have d : Duo 18 true M Q V Q' V' f g t :=
    ⟨⟨a.maximal,a.positive,a.before,a.hit,show 0<deriv (inertiaAt M f) t by
      linarith only [a.slope]⟩,
     ⟨b.maximal,b.positive,b.before,b.hit,show 0<deriv (inertiaAt M g) t by
      linarith only [b.slope]⟩,hb,j.spin,by linarith only [j.margin],by linarith only [j.upper]⟩
  refine ⟨M,hg,hr,fun s hs => ?_⟩
  obtain ⟨l,hl,ht⟩ := Similarity.scale_exists hs a.positive
  exact ⟨_,_,_,_,_,_,d.rescale hl hs ht⟩

theorem stationary (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Known.Ratios M ∧
      ∀ s : ℝ, 0<s → ∃ Q V Q' V' f g, Duo 19 false M Q V Q' V' f g s := by
  obtain ⟨M,hg,hr,hw⟩ := Known.exactly_twenty G hG
  obtain ⟨t,Q,V,Q',V',f,g,j,hb,_,_⟩ := hw.exists
  have a := j.first
  have b := j.second
  have d : Duo 19 false M Q V Q' V' f g t :=
    ⟨⟨a.maximal,a.positive,a.before,a.hit,a.slope⟩,
     ⟨b.maximal,b.positive,b.before,b.hit,b.slope⟩,hb,j.spin,
     by linarith only [j.margin],by linarith only [j.upper]⟩
  refine ⟨M,hg,hr,fun s hs => ?_⟩
  obtain ⟨l,hl,ht⟩ := Similarity.scale_exists hs a.positive
  exact ⟨_,_,_,_,_,_,d.rescale hl hs ht⟩

end Dates
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
