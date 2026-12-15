module

public import ThreeBody.SpaceFlyoutRadialData
public import ThreeBody.SpaceNewtonTransportLinear

/-! # Uniform exterior corrections with no lower bound on the inner radius -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
open Flyout (left right)
open Scattering (remValue remForce arc arc_left arc_right)
open Newton.Transport (variation variation_smul near_remainder)

/-- The reduced exterior potential without G or the total mass. -/
def outside (M : Masses) (P : Triple3) : ℝ :=
  left M/‖P.2.1-P.1‖ + right M/‖P.2.2-P.1‖

def surplus (M : Masses) (P : Triple3) : ℝ :=
  outside M P - (Detection.outerRadius M P)⁻¹

def residual (M : Masses) (P : Triple3) : E :=
  left M • remForce M P (-right M) + right M • remForce M P (left M)

lemma potential_split (M : Masses) (P : Triple3) :
    surplus M P = left M*remValue M P (-right M) + right M*remValue M P (left M) := by
  have h := Flyout.split M
  unfold surplus outside remValue Scattering.defect
  rw [←arc_left M P,←arc_right M P]
  simp only [arc,Scattering.center,real_inner_smul_right,norm_neg,Detection.outerRadius,div_eq_mul_inv]
  linear_combination (‖Flyout.offset M P‖⁻¹)*h

lemma force_split (M : Masses) (P : Triple3) :
    Flyout.offset M (M.accel P) =
      Detection.gravity M • (residual M P - pull (Flyout.offset M P)) := by
  have hh : pull (Scattering.center M P) = -pull (Flyout.offset M P) := by
    simp [Scattering.center,pull,norm_neg]
  have he : left M • pull (Scattering.center M P) + right M • pull (Scattering.center M P) =
      -pull (Flyout.offset M P) := by rw [←add_smul,Flyout.split,one_smul,hh]
  rw [Flyout.offset_accel,Detection.gravity]
  congr 1
  rw [←arc_left M P,←arc_right M P,residual]
  simp only [remForce,Scattering.residual,arc,variation_smul]
  rw [sub_eq_add_neg _ (pull (Flyout.offset M P)),←he]
  module

lemma edge_small (ha : |a| ≤ 1) (P : Triple3) :
    ‖a • pair P‖ ≤ innerRadius P := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

lemma Leg.space (g : Leg M f) (ht : g.T ≤ t) (ha : |a| ≤ 1) :
    gap g t + ‖a • pair (f t)‖ ≤ ‖Scattering.center M (f t)‖ := by
  rw [Scattering.center,norm_neg,gap,clearance]
  change rho M f t-g.L+_ ≤ rho M f t
  linarith only [edge_small ha (f t),g.tail.short t ht]

namespace Leg
variable (g : Leg M f)
include g

lemma rem_field (ha : |a| ≤ 1) :
    Decay 4 (fun t => remForce M (f t) a) := by
  apply g.scaled (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg g.L))
  filter_upwards [g.late] with t ht
  have hp : 0 < gap g t := g.tail.positive ht
  exact (near_remainder hp (g.space ht ha)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((edge_small ha _).trans (g.tail.short _ ht).le) 2) (by norm_num)) (by positivity))

lemma rem_potential (ha : |a| ≤ 1) :
    Decay 3 (fun t => remValue M (f t) a) := by
  apply g.scaled (sq_nonneg g.L)
  filter_upwards [g.late] with t ht
  have hp : 0 < gap g t := g.tail.positive ht
  have he := g.space ht ha
  have hb : gap g t ≤ ‖Scattering.center M (f t) + a • pair (f t)‖ := by
    have hz := norm_sub_le (Scattering.center M (f t) + a • pair (f t)) (a • pair (f t))
    rw [add_sub_cancel_right] at hz
    exact le_of_add_le_add_right (he.trans hz)
  exact (Scattering.defect_bound hp ((le_add_of_nonneg_right (norm_nonneg _)).trans he)
    hb).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((edge_small ha _).trans (g.tail.short _ ht).le) 2) (by positivity))

lemma monopole : Decay 3 (fun t => surplus M (f t)) := by
  simp only [potential_split]
  exact ((g.rem_potential (by rw [abs_neg,abs_of_pos (right_pos M)]; exact Detection.right_unit M)).const_mul _).add ((g.rem_potential (by
      rw [abs_of_pos (left_pos M)]; exact Detection.left_unit M)).const_mul _)

lemma gradient : Decay 4 (fun t => residual M (f t)) :=
  ((g.rem_field (by rw [abs_neg,abs_of_pos (right_pos M)]; exact Detection.right_unit M)).const_smul _).add ((g.rem_field (by
      rw [abs_of_pos (left_pos M)]; exact Detection.left_unit M)).const_smul _)

end Leg

end RadialPhase
end Tidal

end ThreeBody.Space
