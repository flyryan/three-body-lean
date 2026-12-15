module

public import ThreeBody.SpatialEscapeGain

/-! # Strict monotonicity on each side of the critical length -/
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


lemma strict_cheaper (hl : 0 ≤ l) (hh : l < L) (hn : heavy M * L < R) :
    scale M * potential M R l < scale M * potential M R L := by
  have aux (s : ℝ) (hs : s ∈ Icc l L) :=
    point_pos (light_pos M) (heavy_pos M) (hl.trans hs.1)
      ((mul_le_mul_of_nonneg_left hs.2 (heavy_pos M).le).trans_lt hn)
  have hd : ContinuousOn (potential M R) (Icc l L) := by
    intro s hs
    obtain ⟨h₁,h₂,_⟩ := aux s hs
    exact (work_stretch h₁ h₂).continuousAt.continuousWithinAt
  refine mul_lt_mul_of_pos_left (strictMonoOn_of_deriv_pos (convex_Icc l L) hd ?_
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh) (scale_pos M)
  intro s hs
  rw [interior_Icc] at hs
  obtain ⟨h₁,h₂,_⟩ := aux s (Ioo_subset_Icc_self hs)
  unfold potential
  rw [(work_stretch h₁ h₂).deriv]
  exact stretch_pos (light_pos M) (heavy_pos M) (hl.trans_lt hs.1)
    ((mul_le_mul_of_nonneg_left hs.2.le (heavy_pos M).le).trans_lt hn)

lemma cost_on (hl : 0 < l) (hn : heavy M*L < R) :
    ContinuousOn (cost M R) (Icc l L) := by
  intro s hs
  exact (cost_rate (hl.trans_le hs.1) ((mul_le_mul_of_nonneg_left hs.2
    (heavy_pos M).le).trans_lt hn)).continuousAt.continuousWithinAt

lemma declines (hr : 0 < R) (hl : 0 < l) (hh : l < L) (hx : L ≤ critical M R) :
    cost M R L < cost M R l := by
  obtain ⟨_,hn,he⟩ := critical_spec M hr
  have ho := (mul_le_mul_of_nonneg_left hx (heavy_pos M).le).trans_lt hn
  apply strictAntiOn_of_deriv_neg (convex_Icc l L) (cost_on hl ho) _
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh
  intro u hu
  rw [interior_Icc] at hu
  have ha := hl.trans hu.1
  have hb := hu.2.trans_le hx
  have hc := (mul_le_mul_of_nonneg_left hb.le (heavy_pos M).le).trans_lt hn
  rw [(cost_rate ha hc).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr ((marginal_lt ha hb hn).trans_eq he)) (pow_pos ha 2)

lemma climbs (hr : 0 < R) (hx : critical M R ≤ l) (hh : l < L) (hn : heavy M*L < R) :
    cost M R l < cost M R L := by
  obtain ⟨hk,_,he⟩ := critical_spec M hr
  apply strictMonoOn_of_deriv_pos (convex_Icc l L) (cost_on (hk.trans_le hx) hn) _
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh
  intro u hu
  rw [interior_Icc] at hu
  have h := hx.trans_lt hu.1
  have ha := hk.trans h
  have hc := (mul_le_mul_of_nonneg_left hu.2.le (heavy_pos M).le).trans_lt hn
  rw [(cost_rate ha hc).deriv]
  exact div_pos (sub_pos.mpr (he ▸ marginal_lt hk h hc)) (pow_pos ha 2)

end Tidal.Endpoint

end ThreeBody.Space
