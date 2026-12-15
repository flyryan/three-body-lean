module

public import ThreeBody.SpatialPassageAllowance

/-! # Burrau speed bounds from the state at time 72 -/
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
open Seven (masses)
open Search (realize)
open Newton.Burrau (terminal)

theorem first_reading (h : Newton.Burrau.Exit P Z) (he : masses.energyOf P Z ≤ -12)
    (hq : ‖P-realize terminal.q‖ ≤ (1/10000:ℚ))
    (hv : ‖Z-realize terminal.v‖ ≤ (1/10000:ℚ)) :
    Reading allowance P Z 9 (35/100) := by
  obtain ⟨hw,ht⟩ := allowance_loss (allowance_gap h)
  have hp : 85/100 ≤ ‖pair P‖ := by
    have hx : pair P 0 ≤ -85/100 := (Newton.Burrau.q_box hq).x0.2
    have hu : |pair P 0| ≤ ‖pair P‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (pair P) 0
    linarith only [hx,(abs_le.mp hu).1]
  have hz : 198/100 ≤ ‖pair Z‖ := by
    have hx : pair Z 0 ≤ -198/100 := (Newton.Burrau.v_box hv).u0.2
    have hu : |pair Z 0| ≤ ‖pair Z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (pair Z) 0
    linarith only [hx,(abs_le.mp hu).1]
  refine ⟨adjustable h he,by norm_num,?_,by linarith only [burrau_spin hq hv,ht]⟩
  have hh := binary_floor (by norm_num) hp masses Z
  rw [show gm masses = 9 by norm_num [gm,masses]] at hh
  linarith only [hh,hw,pow_le_pow_left₀ (by norm_num) hz 2]

lemma first_bands : Bands masses (-12) 9 (35/100) 3 4 19 := by
  constructor <;> norm_num [lowSpeed,highSpeed,gm,Flyout.innerMass,Flyout.outerMass,
    Masses.total,left,right,masses]

lemma first_cost :
    Reject masses (right masses) 9 (35/100) ∧ Reject masses (-left masses) 9 (35/100) := by
  norm_num [Reject,Beyond.ratio,gm,Masses.total,left,right,masses]

end Tidal.Passage

end ThreeBody.Space
