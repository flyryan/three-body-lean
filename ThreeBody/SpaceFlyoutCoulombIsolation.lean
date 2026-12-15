module

public import ThreeBody.SpaceFlyoutCoulombProximity

/-! # Two different pairs cannot both be that close -/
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


def gap (M : Masses) := √(1/(2*(innerMass M+16*outerMass M)))

lemma gap_pos (M : Masses) : 0 < gap M := by
  have hx := inner_pos M
  have hy := outer_pos M
  unfold gap
  positivity

lemma gap_eq (M : Masses) :
    (innerMass M+16*outerMass M)*gap M ^ 2 = 1/2 := by
  have hx := inner_pos M
  have hy := outer_pos M
  have hh : 0 < innerMass M+16*outerMass M := by positivity
  rw [gap,Real.sq_sqrt (by positivity)]
  field_simp

include j

lemma far_enough (ht : 0 ≤ t) (hr : lengthAt f t ≤ gap M*radiusAt M f t) :
    4*(gap M*radiusAt M f t) < rho M f t := by
  by_contra! h
  have hp := j.pos ht
  have he : inertiaAt M f t ≤ inertiaAt M f t / 2 := by
    calc
      _ = _ := split_size M f t
      _ ≤ innerMass M*(gap M*radiusAt M f t)^2 +
          outerMass M*(4*(gap M*radiusAt M f t))^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (norm_nonneg _) hr _) (inner_pos M).le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (norm_nonneg _) h _) (outer_pos M).le)
      _ = ((innerMass M+16*outerMass M)*gap M^2)*radiusAt M f t^2 := by ring
      _ = _ := by rw [gap_eq,j.rad_sq ht];ring
  linarith only [hp,he]

lemma far_sep (ht : 0 ≤ t) (hr : lengthAt f t ≤ gap M*radiusAt M f t) :
    3*(gap M*radiusAt M f t) < separation (f t) := by
  have ha : -(lengthAt f t) ≤ separation (f t)-rho M f t :=
    (abs_le.mp (near_pair M (f t))).1
  linarith only [j.far_enough ht hr,hr,ha]

lemma no_tie (hf : Tendsto (score M e f) atTop atTop) :
    ∀ᶠ t in atTop, lengthAt f t ≠ gap M * radiusAt M f t := by
  filter_upwards [eventually_ge_atTop (0:ℝ),j.some_short hf (gap_pos M)] with t ht hh
  intro h
  have hs := j.far_sep ht h.le
  have hp := mul_pos (gap_pos M) (j.rad_pos ht)
  exact hh.elim h.not_lt fun ha => by linarith only [hs,hp,ha]

lemma length_cont (ht : 0 ≤ t) : ContinuousAt (lengthAt f) t :=
  (pair_cont.continuousAt.comp (j.physical ht).cont).norm

end Forward

end Tidal.LongRange

end ThreeBody.Space
