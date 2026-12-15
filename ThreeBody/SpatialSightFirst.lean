module

public import ThreeBody.SpatialSightObserve

/-! # Repeated approach faster than eight in the Burrau box -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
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

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
open Seven (masses initial)
open Newton.Family (Box9)
open Newton.Radix (Ledger release)
open Newton.Burrau (terminal)

theorem first_margin : Margin masses (35/100) 3 25 8 := by
  constructor <;> norm_num [gm, right, left, masses]

theorem first (cert : Ledger release terminal)
    (hp : Box9 (1/2^1200) Q initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Repeated masses (1/2500) 4 19 8 Q V f := by
  obtain ⟨f,hw,hf⟩ := Passage.first_triangle cert hp hv
  have nr : Nearby ((1/2^1200:ℚ):ℝ) Q V :=
    ⟨Newton.Radix.witness_radius,by push_cast;exact hp,by push_cast;exact hv⟩
  have hb : 1/(2:ℝ)^1200 ≤ 1/10000000 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (10000000:ℝ) ≤ 2^24)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : (24:ℕ) ≤ 1200)))
  have hr : ratio masses ≤ 2 := by norm_num [ratio,left,right,Masses.total,masses]
  refine ⟨f,observe (by norm_num) nr.energy hw (Passage.first_terminal cert nr hw.maximal)
    Passage.first_bands first_margin ?_,fun _ h => hf _ h.toMeasured⟩
  apply (Passage.box_bound hb hp hv Passage.burrau_size hr).trans
  norm_num [ratio,Passage.allowance,left,right,Masses.total,masses]

end Tidal.Sight

end ThreeBody.Space
