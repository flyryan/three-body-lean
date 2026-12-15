module

public import ThreeBody.SpaceFlyoutCoulombBalanceLaw

/-! # Controlling a normalized edge by the radial increase -/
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

open RadialPhase (pairing)

def portion (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  innerMass M * lengthAt f t ^ 2 / inertiaAt M f t

lemma contribution (M : Masses) (P : Triple3) :
    innerMass M * ‖pair P‖^2 ≤ M.spread P := by
  rw [Flyout.kinetic_identity]
  exact le_add_of_nonneg_right (mul_nonneg (outer_pos M).le (sq_nonneg _))

lemma component (M : Masses) (Q V : Triple3) :
    (innerMass M * ⟪pair Q,pair V⟫)^2 ≤ M.spread Q*M.spread V := by
  rw [mul_pow,←sq_abs ⟪_,_⟫]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (pair Q) (pair V)) 2
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (innerMass M))).trans
  rw [mul_pow,sq (innerMass M),mul_mul_mul_comm]
  exact mul_le_mul (contribution M Q) (contribution M V)
    (mul_nonneg (inner_pos M).le (sq_nonneg _)) (Ejection.kinetic_nonneg M Q)

lemma control {k d x L y : ℝ} (hk : 0 < k) (hd : 0 < d) (hy : k ≤ y)
    (hs : k*L ≤ d^2) (hx : x^2 ≤ d^2+L*y) :
    k*x ≤ 2*d*y := by
  have hp := hk.trans_le hy
  have h₁ : k^2*d^2 ≤ y^2*d^2 := by gcongr
  have h₂ : k^2*L*y ≤ d^2*y^2 := by
    calc
      _ = (k*L)*(k*y) := by ring
      _ ≤ d^2 * (y*y) := mul_le_mul hs (by gcongr)
        (mul_nonneg hk.le hp.le) (sq_nonneg _)
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg k),h₁,h₂,
    mul_nonneg (sq_nonneg d) (sq_nonneg y)]

include j

lemma portion_cont (ht : 0 ≤ t) : ContinuousAt (portion M f) t :=
  (((pair_cont.continuousAt.comp (j.physical ht).cont).norm.pow 2).const_mul
    (innerMass M)).div (j.size_rate ht).continuousAt (j.pos ht).ne'

lemma component_le (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    (innerMass M * pairing f t)^2 ≤ dilationAt M f t^2 +
      radiusAt M f t*(potential M f t-score M e f t) := by
  have h := component M (f t) (deriv f t)
  rw [j.kinetic ht ho] at h
  apply h.trans
  apply le_of_eq
  rw [mul_sub,mul_comm _ (score M e f t),j.identity ht,potential,
    ←mul_assoc (radiusAt M f t),mul_comm (radiusAt M f t),mul_assoc (2*_),
    ←sq,j.rad_sq ht]
  unfold inertiaAt
  ring

lemma level (ht : 0 ≤ t) (hk : kappa M ≤ score M e f t) :
    kappa M * radiusAt M f t ≤ dilationAt M f t^2 := by
  apply (mul_le_mul_of_nonneg_right hk (j.rad_pos ht).le).trans
  rw [j.identity ht]
  exact sub_le_self _ (mul_nonneg (mul_nonneg two_pos.le j.energy) (j.pos ht).le)

end Forward

end Tidal.LongRange

end ThreeBody.Space
