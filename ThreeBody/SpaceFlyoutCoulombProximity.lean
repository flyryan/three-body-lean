module

public import ThreeBody.SpaceFlyoutCoulombShape

/-! # Large expansion score forces a close pair -/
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


lemma binding_bound (M : Masses) {b : ℝ} (hb : 0 < b)
    (hr : b ≤ innerRadius P) (hs : b ≤ separation P) :
    M.binding P ≤ Ejection.weight M / b := by
  rw [←BoundedPair.total_weight,add_div,add_comm]
  exact (BoundedPair.binding_le M hb hs).trans
    (add_le_add (div_le_div_of_nonneg_left (binding_pos M).le hb hr) le_rfl)

lemma away (hs : 0 < separation P) (hr : 0 < innerRadius P) :
    Sundman.ordinary P := by
  rw [ordinary_edges]
  have hh := lt_min_iff.mp hs
  exact ⟨norm_pos_iff.mp hh.1,norm_pos_iff.mp hr,norm_pos_iff.mp
    (by rw [norm_sub_rev];exact hh.2)⟩

include j in
/-- If every side is at least b times the radius, the score is bounded. -/
lemma bounded_score (ht : 0 ≤ t) (hb : 0 < b) (hr : b*radiusAt M f t ≤ lengthAt f t)
    (hs : b*radiusAt M f t ≤ separation (f t)) :
    score M e f t ≤ 2*Ejection.weight M/b := by
  have hp := j.rad_pos ht
  have h := mul_pos hb hp
  refine (j.ceiling ht (away (h.trans_le hs) (h.trans_le hr))).trans ?_
  rw [potential]
  calc
    _ ≤ 2*(Ejection.weight M/(b*radiusAt M f t))*radiusAt M f t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (binding_bound M h hr hs) (by norm_num)) hp.le
    _ = _ := by field_simp

lemma split_sep (P : Triple3) :
    separation P = min (innerRadius (Ejection.Cycle.labels P)) (innerRadius (Ejection.Cycle.labels (Ejection.Cycle.labels P))) := by
  change min ‖P.2.1-P.1‖ ‖P.2.2-P.1‖ = min ‖P.1-P.2.2‖ ‖P.2.1-P.1‖
  rw [min_comm,norm_sub_rev P.1]

include j in
lemma some_short (hf : Tendsto (score M e f) atTop atTop) (hb : 0 < b) :
    ∀ᶠ t in atTop, lengthAt f t < b*radiusAt M f t ∨
      separation (f t) < b*radiusAt M f t := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    hf.eventually (eventually_gt_atTop (2*Ejection.weight M/b))] with t ht hh
  exact or_iff_not_imp_left.mpr fun h =>
    lt_of_not_ge fun hs => hh.not_ge (j.bounded_score ht hb (le_of_not_gt h) hs)

end Forward

end Tidal.LongRange

end ThreeBody.Space
