module

public import ThreeBody.SpatialPassageBoxes

/-! # The 36–77–85 speed bounds from the state at time 67 -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Newton.Pythagoras
open Search (realize)

theorem second_reading (hq : ‖P-realize finalBox.q‖ ≤ (1/10000:ℚ))
    (hv : ‖Z-realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    Reading alternative P Z 14 (11/4) := by
  have hp := q_bounds hq
  obtain ⟨hw,ht⟩ := alternative_losses (alternative_gap hp)
  have hx : 1233/100 ≤ ‖pair P‖ :=
    hp.x1.1.trans (le_trans (le_abs_self _) (by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (pair P) 1))
  refine ⟨alternative_check hq hv,by norm_num,?_,by linarith only [right_spin hq hv,ht]⟩
  have hh := binary_floor (by norm_num) hx system Z
  rw [show gm system = 162 by norm_num [gm,system]] at hh
  linarith only [hh,hw,sq_nonneg ‖pair Z‖]

lemma second_bands : Bands system (-250) 14 (11/4) (47/10) 5 50 := by
  constructor <;> norm_num [lowSpeed,highSpeed,gm,Flyout.innerMass,Flyout.outerMass,
    Masses.total,left,right,system]

lemma second_cost :
    Reject system (right system) 14 (11/4) ∧ Reject system (-left system) 14 (11/4) := by
  norm_num [Reject,Beyond.ratio,gm,Masses.total,left,right,system]

end Tidal.Passage

end ThreeBody.Space
