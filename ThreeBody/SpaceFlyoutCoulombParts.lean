module

public import ThreeBody.SpaceFlyoutCoulombPositive

/-! # Dilation separates into the two Jacobi contributions at all times -/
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

namespace Forward
variable (j : Forward M e D f)

open Detection (rho innerRadius outerRadius)
open Ejection (near_pair)
open BoundedPair (binding binding_pos)

open Ejection (radialSpeed)
open RadialPhase (pairing)


def innerWork (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  innerMass M * pairing f t

lemma core_away (M : Masses) {a : ℝ}
    (ha : 0 < a) (hr : lengthAt f t ≤ a) (hy : 4*a < rho M f t) :
    0 < separation (f t) := by
  have h : -(lengthAt f t) ≤ separation (f t)-rho M f t :=
    (abs_le.mp (near_pair M (f t))).1
  linarith only [hr,ha,hy,h]

include j

lemma work_split (ht : 0 ≤ t) (hs : 0 < separation (f t)) (hr : 0 < rho M f t) :
    dilationAt M f t =
      innerWork M f t + outerMass M*(radialSpeed M f t*rho M f t) := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · rw [j.impact_speed ht hz.symm,innerWork,RadialPhase.pairing_zero hz.symm,mul_zero,zero_add]
  have hi := ((j.physical ht).regular (away hs hz)).2.1.hasDerivAt
  have hx : HasDerivAt (fun u => lengthAt f u^2) (2*pairing f t) t :=
    (pair_deriv hi).norm_sq
  have hy := (Ejection.spectator_diff (j.physical ht) hs).hasDerivAt.norm_sq
  have hw : HasDerivAt (inertiaAt M f)
      (innerMass M*(2*pairing f t) +
        outerMass M*(2*⟪jacobi M f t,deriv (jacobi M f) t⟫)) t := by
    rw [show inertiaAt M f = fun u =>
        innerMass M * lengthAt f u ^ 2 + outerMass M*‖jacobi M f u‖^2
      from funext (split_size M f)]
    exact (hx.const_mul _).add (hy.const_mul _)
  have hs' : radialSpeed M f t*rho M f t =
      ⟪jacobi M f t,deriv (jacobi M f) t⟫ := div_mul_cancel₀ _ hr.ne'
  rw [hs',innerWork]
  linarith only [hw.unique (j.size_rate ht)]

lemma work_bound (ht : 0 ≤ t) (hs : lengthAt f t ≤ separation (f t)) :
    innerWork M f t^2 ≤
      innerMass M * (2*e*lengthAt f t ^ 2 + 2*Ejection.weight M * lengthAt f t) := by
  have hm := inner_pos M
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · rw [innerWork,RadialPhase.pairing_zero hz.symm,←hz]
    simp
  have ho := away (hz.trans_le hs) hz
  have hh := j.kinetic ht ho
  have he : M.binding (f t) ≤ Ejection.weight M / lengthAt f t :=
    binding_bound M hz le_rfl hs
  have hc : innerMass M * ‖pair (deriv f t)‖^2 ≤
      2*e + 2*(Ejection.weight M / lengthAt f t) :=
    (contribution M _).trans (hh.le.trans (by gcongr))
  rw [innerWork,mul_pow,pairing,←sq_abs ⟪_,_⟫]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm _ _) 2) (sq_nonneg (innerMass M))).trans ?_
  rw [mul_pow]
  change innerMass M ^ 2 * (lengthAt f t^2 * _) ≤ _
  have hi := mul_le_mul_of_nonneg_left hc
    (mul_nonneg hm.le (sq_nonneg (lengthAt f t)))
  field_simp at hi
  linarith only [mul_le_mul_of_nonneg_left hi (mul_pos hm hz).le]

end Forward

end Tidal.LongRange

end ThreeBody.Space
