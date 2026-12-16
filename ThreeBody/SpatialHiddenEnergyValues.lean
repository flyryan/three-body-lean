module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeRule

/-! # Energy enclosures for both alternatives -/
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
variable {side : Bool} {x₀ : Point 12}

def firstFloor (side : Bool) : ℤ := if side then -104521 else -690903
def secondFloor (side : Bool) : ℤ := if side then 2195 else -532378

/-- Narrow rigorous intervals for both energies, independently of G. -/
theorem energies (h : Root side x₀) :
    reached (10^6) (firstFloor side) (energyA x₀) ∧
    reached (10^6) (secondFloor side) (energyB x₀) := by
  have h0 := h.coordinates 0
  have h8 := h.coordinates 8
  have h9 := h.coordinates 9
  have h10 := h.coordinates 10
  have h11 := h.coordinates 11
  have hl := mul_lt_mul_of_pos_left h9.1 h.signs.cusp
  have hu := mul_lt_mul_of_pos_left h9.2 h.signs.cusp
  cases side <;>
    norm_num [reached,floors,Matrix.cons_val,firstFloor,secondFloor,energyA,energyB,vB,gA]
      at h0 h8 h10 h11 hl hu ⊢ <;>
    constructor <;> constructor <;> linarith only [h0,h8,h10,h11,hl,hu]

theorem large_gap (h : Root side x₀) : energyA x₀+1/10 < energyB x₀ := by
  have he := energies h
  cases side <;> norm_num [firstFloor,secondFloor,reached] at he <;> linarith only [he]
end Hidden

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
