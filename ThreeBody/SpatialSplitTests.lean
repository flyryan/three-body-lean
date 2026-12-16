module

public import ThreeBody.SpatialLiftCount

/-! # From a contact description to the angular tests -/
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


theorem ScaleFor.launch (h : ScaleFor i M R ℓ) (hi : Possible i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V D f, Launch i M R ℓ t Q V D f := by
  have hx : 0 < ‖point R‖ := by rw [length h.far]; exact h.far
  filter_upwards [Fork.actual M (energy i) hx (velocity i R) hi.unit] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  exact ⟨Q,V,D,f,hi,h,j⟩

namespace Describes
variable {x : Trial t} {j : x.View} (h : Describes j i)
include h

theorem rows :
    Readout (Sweep.readings x.size t) i.I i.Λ i.z i.p i.y i.V i.a i.g i.h i.w i.r := by
  constructor
  · exact h.reads 0 (by decide)
  · exact h.reads 1 (by decide)
  · exact h.reads 2 (by decide)
  · exact h.reads 3 (by decide)
  · exact h.reads 4 (by decide)
  · exact h.reads 5 (by decide)
  · exact h.reads 6 (by decide)
  · exact h.reads 7 (by decide)
  · exact h.reads 8 (by decide)
  · exact h.reads 9 (by decide)
  · exact h.reads 10 (by decide)
  · exact h.reads 11 (by decide)
  · exact h.reads 12 (by decide)
  · exact h.reads 13 (by decide)
  · exact h.reads 14 (by decide)

theorem tests : x.secondTest=second i.h i.z ∧ x.angularTest=i.h*i.z*(i.y-i.p*i.z) := by
  have he : x.spin=i.I^2*i.V-(i.I*i.p)^2 := by
    rw [←h.square,spin]
    ring
  exact (Sweep.scan h.rows h.possible.size h.possible.cusp h.signed.symm he).2

end Describes

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
