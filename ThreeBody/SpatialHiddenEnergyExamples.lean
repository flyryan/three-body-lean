module

public import ThreeBody.SpatialHiddenEnergyPhysical
public import ThreeBody.SpatialHiddenEnergyValues
public import ThreeBody.SpatialHiddenEnergyBound
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeControls

/-! # Physical examples with hidden energies and sharp error limits -/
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


namespace Hidden
open Program
open Program.ProofBox (Plan Point sim_ball reaches_sound solve reached reaches read_half stationary_term)
open Program.ProofBox.Free
open scoped Program.ProofBox
open Enclosures
open Measurement

/-- A concrete two-candidate experiment, keeping all quantitative bounds
on the same two physical motions. -/
structure Experiment (side : Bool) (M N : Masses) (Q V P W : Triple3)
    (f g : ℝ → Triple3) (t c d₀ : ℝ) : Prop where
  flight : Witness side M N Q V P W f g t
  first : reached (10^6) (firstFloor side) (M.energyOf Q V)
  second : reached (10^6) (secondFloor side) (N.energyOf P W)
  apart : M.energyOf Q V+1/10 < N.energyOf P W
  leading : Critical (inertiaAt M f) (inertiaAt N g) t 26 c
  correction : term (chart (inertiaAt M f) t) 28-term (chart (inertiaAt N g) t) 28=d₀
  boundary : if side then
      Measurement.Clear (inertiaAt M f) (inertiaAt N g) t (|c|/2) (26/3)
    else Tie (inertiaAt M f) (inertiaAt N g) t (|c|/2) (26/3)

theorem examples (side : Bool) :
    ∃ c d₀ : ℝ, reached (10^15) (lastFloor side) c ∧
      reached (10^15) (nextFloor side) d₀ ∧
      ∀ G : ℝ, 0<G → ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Ranges side M N ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V P W f g, Experiment side M N Q V P W f g t c d₀ := by
  obtain ⟨x,h,he⟩ := both side
  refine ⟨terminal x,nextGap x,h.separation,he,?_⟩
  intro G hG
  obtain ⟨M,_,_,hM,u₀,h₁⟩ := h.possibleA.provide hG
  obtain ⟨N,_,_,hN,v₀,h₂⟩ := h.possibleB.provide hG
  refine ⟨M,N,hM,hN,h.ranges u₀ v₀,?_⟩
  filter_upwards [h₁,h₂] with t ht ht'
  obtain ⟨_,_,_,_,j⟩ := ht
  obtain ⟨_,_,_,_,l⟩ := ht'
  obtain ⟨ha,hb⟩ := Root.energies j l
  have hp := actual j l h he
  refine ⟨_,_,_,_,_,_,h.witness j l,?_,?_,?_,hp.1,delta28 j l,hp.2⟩
  · rw [ha]
    exact (energies h).1
  · rw [hb]
    exact (energies h).2
  rw [ha,hb]
  exact large_gap h

variable {side : Bool} {d₀ κ : ℝ}

/-- Common noisy data defeat any method claiming absolute error 1/20
or less for both energies. The same observation defeats all such methods. -/
theorem Experiment.obstruction (h : Experiment side M N Q V P W f g t c d₀)
    (ht : Tie (inertiaAt M f) (inertiaAt N g) t κ (26/3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ y,
      Measurement.Near (inertiaAt M f) y t δ κ (26/3) ∧ Measurement.Near (inertiaAt N g) y t δ κ (26/3) ∧
      ∀ estimate : (ℝ → ℝ) → ℝ, 1/20 < |estimate y-M.energyOf Q V| ∨
        1/20 < |estimate y-N.energyOf P W| := by
  filter_upwards [ht] with δ hδ
  obtain ⟨y,ha,hb⟩ := hδ
  refine ⟨y,ha,hb,fun estimate => ?_⟩
  by_contra! hh
  have h₁ := abs_le.mp hh.1
  have h₂ := abs_le.mp hh.2
  linarith only [h₁,h₂,h.apart]
end Hidden

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
