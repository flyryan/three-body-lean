module

public import ThreeBody.SpatialSplitLow

/-! # A nonzero difference proportional to the angular velocity -/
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

namespace TurningRay
variable {r₀ : ℝ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3400 in
lemma read16 (r u a : ℝ) : (first r u a).c16=(next r u a).c16 := by
  simp only [first,next,Data.c16]
  ring_nf
  rw [Z_eight,Z_six,Z_four,Z_sq,W_cube,W_sq,V₀]
  ring

set_option maxHeartbeats 800000 in
lemma delta (r u a : ℝ) :
    (first r u a).c17-(next r u a).c17= -10017/218416*H*L₀*u := by
  simp only [first,next,Data.c17,response,shift₂,shift₃,shift₄,L2,L3,L4]
  ring_nf
  rw [Z_six,Z_four,Z_sq,W_sq]
  ring

lemma agree (r u a : ℝ) (hn : n≤16) :
    (first r u a).coefficient n=(next r u a).coefficient n := by
  interval_cases n <;> rw [Data.coefficient,Data.coefficient]
  all_goals first | rfl | exact read10 r u a | exact read12 r u a | exact read13 r u a |
    exact read14 r u a | exact read15 r u a | exact read16 r u a

lemma split (r a : ℝ) (hu : u≠0) :
    (first r u a).coefficient 17≠(next r u a).coefficient 17 := by
  rw [Data.coefficient,Data.coefficient,←sub_ne_zero,delta]
  have hh := H_zero
  have hl := L_pos
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hh.ne') hl.ne') hu

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
