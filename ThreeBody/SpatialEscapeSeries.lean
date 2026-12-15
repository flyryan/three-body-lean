module

public import ThreeBody.SpatialEscapeComparison

/-! # Comparison with the integrated series bound -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


lemma sorted (M : Masses) : light M ≤ heavy M :=
  (min_le_left _ _).trans (le_max_left _ _)

/-- The series majorant in the integrated inequality on p. 187 of
Griffith, with the common gravitational factor removed. -/
def series (a b R L : ℝ) :=
  1/R + a*(b*L)^2/(R^2*(R-b*L)) + b*(a*L)^2/(R^2*(R-a*L))

lemma split_work (ha : 0 < a) (hb : 0 < b) (h : a + b = 1)
    (hl : 0 ≤ L) (hn : b*L < R) :
    work a b R L =
      1/R + a*(b*L)^2/(R^2*(R-b*L)) + b*(a*L)^2/(R^2*(R+a*L)) := by
  obtain ⟨hn₁,hn₂,_⟩ := point_pos ha hb hl hn
  have hr := (mul_nonneg hb.le hl).trans_lt hn
  rw [work,show 1/R = (a+b)/R by rw [h]]
  field_simp
  ring

lemma below_series (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) (hab : a ≤ b)
    (hl : 0 < L) (hn : b*L < R) :
    work a b R L < series a b R L := by
  rw [split_work ha hb h hl.le hn,series,add_lt_add_iff_left]
  have hr := (mul_pos hb hl).trans hn
  have hp := (mul_le_mul_of_nonneg_right hab hl.le).trans_lt hn
  exact div_lt_div_of_pos_left (mul_pos hb (pow_pos (mul_pos ha hl) 2))
    (mul_pos (pow_pos hr 2) (sub_pos.mpr hp))
    (mul_lt_mul_of_pos_left ((sub_lt_self R (mul_pos ha hl)).trans (lt_add_of_pos_right R (mul_pos ha hl))) (pow_pos hr 2))

/-- A strict algebraic comparison at the same positive cutoff and radius.
The dynamical hypotheses for retaining that cutoff are separate. -/
theorem improved (hl : 0 < L) (hn : heavy M*L < R) :
    potential M R L < series (light M) (heavy M) R L :=
  below_series (light_pos M) (heavy_pos M) (weights M) (sorted M) hl hn

end Tidal.Endpoint

end ThreeBody.Space
