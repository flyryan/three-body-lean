module

public import ThreeBody.SpatialShearScale

/-! # An explicit relative spin error below one part in ten thousand -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


lemma positiveFactor (hv : 1/2 ≤ v) :
    0 < spinFactor mass 2 v 3 1024 ∧ spinFactor mass 2 v 3 1024 ≤ 1/20000 := by
  have hp : 0 < v := by linarith
  have hm : torqueCost mass 2 3 = 21 := by norm_num [torqueCost,gm,mass]
  rw [spinFactor,hm]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma smallGain (hv : 1/2 ≤ v) : gain mass 2 v 3 1024 ≤ 1/100 := by
  have hp : 0 < v := by linarith
  have hm : poleCost mass 2 3 1024 = 7/4 + (67/2)/1024 := by
    norm_num [poleCost,lenzCost,torqueCost,ratio,gm,Flyout.left,Flyout.right,mass,Masses.total]
  refine max_le ((positiveFactor hv).2.trans (by norm_num)) ?_
  rw [hm]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma margin (hv : 1/2 ≤ v) (hj : 0 ≤ j) :
    (9999/10000)*j +
      spinFactor mass 2 v 3 1024*(j/(1-gain mass 2 v 3 1024)) ≤ j := by
  have h := smallGain hv
  have hp : 0 < 1-gain mass 2 v 3 1024 := by linarith
  have hs := (positiveFactor hv).2
  have ht : spinFactor mass 2 v 3 1024/(1-gain mass 2 v 3 1024) ≤ 1/10000 :=
    (div_le_iff₀ hp).mpr (by linarith)
  rw [←mul_div_assoc,←div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right ht hj]

end Example

end Tidal.Shear

end ThreeBody.Space
