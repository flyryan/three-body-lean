module

public import ThreeBody.SpatialPassageRelative

/-! # Both speeds measured from the escaping body -/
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
def sideB (P : Triple3) := P.1 - P.2.1
def sideC (P : Triple3) := P.1 - P.2.2

lemma outer_offset {Y : ℝ → E} (hy : Tendsto Y atTop (𝓝 W)) (hm : 0 < m) :
    Tendsto (fun t => ‖Y t‖/t^m) (minima f) (𝓝 0) :=
  (hy.norm.div_atTop (tendsto_pow_atTop hm.ne')).mono_left minima_top

lemma jacobi_eq (g : Approach M f m C d W) :
    ∀ᶠ t in atTop, Flyout.offset M (deriv f t) = deriv (jacobi M f) t := by
  let z := g.clock.some
  filter_upwards [regular g,z.late] with t ht hs
  exact (Flyout.offset_deriv M ((z.physical hs).regular ht).2.1.hasDerivAt).deriv.symm

lemma compare_norm (x y : E) (k : ℝ) : |‖x + k • y‖ - |k| * ‖y‖| ≤ ‖x‖ := by
  have hh := abs_norm_sub_norm_le (x+k • y) (k • y)
  rwa [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hh

variable (g : Approach M f m C d W)
include g

lemma single (k : ℝ) (S : Triple3 → E)
    (hs : ∀ V, S V = Flyout.offset M V + k • pair V) :
    Tendsto (fun t => ‖S (deriv f t)‖/t^m) (minima f)
      (𝓝 (|k| * √(2*gm M/gap M C))) := by
  have hy := outer_offset (f:=f) g.velocity g.power
  have he : Tendsto (fun t => ‖S (deriv f t)‖/t^m - |k| * (‖pair (deriv f t)‖/t^m))
      (minima f) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hy
    filter_upwards [(jacobi_eq g).filter_mono minima_top,
      (eventually_gt_atTop (0:ℝ)).filter_mono minima_top] with t ht hp
    rw [hs,ht,←mul_div_assoc,←sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp m)]
    exact div_le_div_of_nonneg_right (compare_norm _ _ _) (by positivity)
  simpa only [sub_add_cancel,zero_add] using! he.add ((speed g).const_mul |k|)

theorem both :
    Tendsto (fun t => ‖sideB (deriv f t)‖/t^m) (minima f)
      (𝓝 (right M * √(2*gm M/gap M C))) ∧
    Tendsto (fun t => ‖sideC (deriv f t)‖/t^m) (minima f)
      (𝓝 (left M * √(2*gm M/gap M C))) := by
  constructor
  · simpa only [abs_of_pos (Flyout.right_pos M)] using single g _ sideB (Flyout.first M)
  simpa only [abs_neg,abs_of_pos (Flyout.left_pos M)] using single g _ sideC (Flyout.second M)

end Tidal.Passage

end ThreeBody.Space
