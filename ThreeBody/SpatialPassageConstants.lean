module

public import ThreeBody.SpatialPassageResonance

/-! # Constant angular momentum and eccentricity of the limiting ellipse -/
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
lemma diagonal (x : E) : moment x x = 0 := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

lemma distribute (x y z : E) : moment x (y-z) = moment x y - moment x z := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

lemma same_moment (t : ℝ) : moment (X t) (Y t) = moment (X 0) (Y 0) := by
  refine Average.zero_rate (g:=fun t => moment (X t) (Y t)) (fun u => ?_) t 0
  have hh := Beyond.angular_rate (g.law.velocity u) (g.law.force u)
  rwa [pull,Average.area_right,Average.area_right,diagonal,smul_zero,smul_zero] at hh

lemma same_eccentricity (t : ℝ) :
    RadialPhase.vector (gm M) (X t) (Y t) = RadialPhase.vector (gm M) (X 0) (Y 0) := by
  refine Average.zero_rate (g:=fun t => RadialPhase.vector (gm M) (X t) (Y t))
    (fun u => ?_) t 0
  have hv : HasDerivAt Y ((0:E)-gm M • pull (X u)) u := by
    rw [zero_sub,←neg_smul]
    exact g.law.force u
  have hh := RadialPhase.vector_rate (gm_pos M) (g.law.clear u) (g.law.velocity u) hv
  simpa only [RadialPhase.reaction,inner_zero_right,mul_zero,zero_div,zero_smul,
    smul_zero,sub_zero] using hh

end Tidal.Passage

end ThreeBody.Space
