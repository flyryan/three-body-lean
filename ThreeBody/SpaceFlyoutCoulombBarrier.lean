module

public import ThreeBody.SpaceFlyoutCoulombGapCost

/-! # A shape threshold and an increase required to leave its neighborhood -/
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
open BoundedPair (binding binding_pos)

def cutoff (M : Masses) (K : ℝ) := innerMass M * (2*binding M/K)^2

lemma cutoff_pos (M : Masses) (hK : 0 < b) : 0 < cutoff M b :=
  mul_pos (inner_pos M) (sq_pos_of_pos (div_pos (mul_pos two_pos (binding_pos M)) hK))

lemma near_potential (M : Masses) (P : Triple3) :
    binding M/‖pair P‖ ≤ M.binding P := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold Masses.binding binding pair
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

include j

lemma floor_edge (ht : 0 ≤ t) (ho : Sundman.ordinary (f t))
    (hK : 0 < b) (hp : potential M f t ≤ b) :
    cutoff M b ≤ portion M f t := by
  have hi := j.rad_pos ht
  have he : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have h : binding M/lengthAt f t ≤ M.binding (f t) := near_potential M (f t)
  have hx : 2*binding M/b*radiusAt M f t ≤ lengthAt f t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    unfold potential at hp
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h) hi.le,
      mul_le_mul_of_nonneg_right hp he.le]
  rw [cutoff,portion,le_div_iff₀ (j.pos ht),mul_assoc,←j.rad_sq ht,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (div_pos (mul_pos two_pos (binding_pos M)) hK).le hi.le) hx _) (inner_pos M).le

lemma portion_rate (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (portion M f)
      ((innerMass M * (2*pairing f t)*inertiaAt M f t -
        innerMass M*lengthAt f t^2*(2*dilationAt M f t)) / inertiaAt M f t^2) t := by
  have hi := ((j.physical ht).regular ho).2.1.hasDerivAt
  have hv : HasDerivAt (fun u => lengthAt f u^2) (2*pairing f t) t :=
    (pair_deriv hi).norm_sq
  exact (hv.const_mul (innerMass M)).div (j.size_rate ht) (j.pos ht).ne'

lemma barrier_rate (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) (hd : 0 < dilationAt M f t)
    (hk : kappa M ≤ score M e f t)
    (hy : kappa M ≤ potential M f t - score M e f t) :
    ∃ d ≥ 0, HasDerivAt (fun u => 4*score M e f u-kappa M*portion M f u) d t := by
  refine ⟨_,?_,((j.score_rate ht ho).const_mul 4).sub
    ((j.portion_rate ht ho).const_mul (kappa M))⟩
  have hi := j.pos ht
  have hm := inner_pos M
  have h := control (kappa_pos M) hd hy (j.level ht hk) (j.component_le ht ho)
  have hx : 0 ≤ kappa M * innerMass M * lengthAt f t^2 * dilationAt M f t :=
    mul_nonneg (mul_nonneg (mul_pos (kappa_pos M) hm).le (sq_nonneg _)) hd.le
  unfold pace
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hi.le,hx]

end Forward

end Tidal.LongRange

end ThreeBody.Space
