module

public import ThreeBody.SpatialAxialGain

/-! # Tradeoff between the two independent mass ratios -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

namespace Axial
variable {q v l : ℝ}

/-- If a smaller mass ratio is to mimic the true one, both
the inclination and the signed imbalance must adjust. -/
lemma share_transform (hs : signature M=signature N) (hc : marker M=marker N) :
    (weight N / weight M)^2 * share N =
      share M * (1 + (ratioOf M-ratioOf N)/(1+ratioOf N)) := by
  have hp := weight_pos M
  have hn := weight_pos N
  have hq := ratio_pos N
  have h := passage hs hc
  rw [div_pow] at h
  rw [div_pow]
  have hv : weight N ^ 3 * ratioOf M * (1+ratioOf N) =
      weight M ^ 3 * ratioOf N * (1+ratioOf M) := by
    field_simp at h
    linarith only [h]
  have he : weight N ^ 2 * share N * (1+ratioOf N) =
      weight M ^ 2 * share M * (1+ratioOf M) := by
    apply mul_left_cancel₀ (mul_pos (ratio_pos M) (ratio_pos N)).ne'
    unfold weight at *
    linear_combination hv
  field_simp
  linarith only [he]

lemma loss (hs : signature M=signature N) (hc : marker M=marker N)
    (hv : v=weight N/weight M) (hl : l=(ratioOf M-ratioOf N)/(1+ratioOf N)) :
    v^2*imbalance N^2=imbalance M^2-((1-v^2)+4*share M*l) := by
  rw [imbalance_sq,imbalance_sq,hv,hl]
  linear_combination -4 * share_transform hs hc

lemma signed_loss (hq : 0 < q) (hv : 0 ≤ v) (hl : 0 < l)
    (hx : q*(1-v^3)=l) :
    2*l < 3*q*(1-v^2) := by
  have hn : v ≠ 1 := by rintro rfl; norm_num at hx;linarith
  have hh : 0 < q*(1-v)^2*(1+2*v) :=
    mul_pos (mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.symm))) (by positivity)
  linarith only [hx,hh]

lemma gain_bound (hl : 0 < l) :
    gain l-27*(1+l) ≤ l*gain l/8 := by
  rw [expansion]
  suffices hh : 0 ≤ 459-27*l-32*l^2+4*l^3 by
    linarith only [mul_nonneg hl.le hh]
  by_cases hs : l ≤ 3
  · nlinarith [pow_pos hl 3]
  have he : 459-27*l-32*l^2+4*l^3 =
      (l-23/4)^2*(4*l+14)+(14*l-31)/8 := by ring
  rw [he]
  have : 0 < 14*l-31 := by linarith
  positivity

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
