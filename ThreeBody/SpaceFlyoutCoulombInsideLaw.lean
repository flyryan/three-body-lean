module

public import ThreeBody.SpaceFlyoutCoulombInsideRate

/-! # A scalar law with vanishing error for the squared separation of the pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

lemma ratio_of_size (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    coefficient M / √(inside M f t) = 2*binding M / lengthAt f t := by
  rw [inside_root,coefficient,mul_comm (2*_)]
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr (inner_pos M)).ne'

def defect (M : Masses) (f : ℝ → Triple3) (W : E) (t : ℝ) :=
  2 * remainder M f t - (outerDD M f t - 2 * leading M W)

namespace Apart
variable (j : Apart M e D f W)
include j

lemma decay : Tendsto (defect M f W) atTop (𝓝 0) := by
  unfold defect
  simpa only [mul_zero,sub_self,sub_zero] using
    (j.loses_binding.const_mul 2).sub (j.curvature.sub_const (2*leading M W))

theorem pulse : Pulse (cost M e W) (coefficient M) (inside M f) := by
  refine ⟨coefficient_pos M,Eventually.of_forall (inside_nonneg _ _),j.bounded,j.smooth,
    fun u => Sundman.ordinary (f u),defect M f W,j.regular_pieces,j.decay,?_⟩
  filter_upwards [j.live,j.local_rate] with t ht he
  intro ho
  have hr : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  refine ⟨mul_pos (inner_pos M) (pow_pos hr _),?_⟩
  have rate : HasDerivAt (insideD M f) (2*(2*e+M.binding (f t)) - outerDD M f t) t :=
    ((dilation_rate j.flow ht.1 ho).const_mul 2).sub (exterior_second j.flow ht.1 ht.2)
  rw [curve,ratio_of_size,show cost M e W + 2*binding M / lengthAt f t + defect M f W t =
    2*(2*e+M.binding (f t)) - outerDD M f t by unfold cost defect remainder; ring]
  exact rate.congr_of_eventuallyEq he

end Apart

end Echo

end Tidal.LongRange

end ThreeBody.Space
