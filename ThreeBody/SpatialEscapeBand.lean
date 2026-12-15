module

public import ThreeBody.SpatialEscapeExact

/-! # Keeping the outside mass clear even at a collision of the pair -/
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
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

def light (M : Masses) := min (left M) (right M)
def heavy (M : Masses) := max (left M) (right M)

lemma light_pos (M : Masses) : 0 < light M := lt_min (left_pos M) (right_pos M)
lemma heavy_pos (M : Masses) : 0 < heavy M := (left_pos M).trans_le (le_max_left _ _)
lemma weights (M : Masses) : light M + heavy M = 1 :=
  (min_add_max _ _).trans (Flyout.split M)

def potential (M : Masses) (R L : ℝ) := work (light M) (heavy M) R L
def strength (M : Masses) (R L : ℝ) := field (light M) (heavy M) R L

lemma positive (hL : 0 ≤ L) (hn : heavy M * L < R) : 0 < potential M R L := by
  obtain ⟨h₁,h₂,_⟩ := point_pos (light_pos M) (heavy_pos M) hL hn
  exact add_pos (div_pos (light_pos M) h₁) (div_pos (heavy_pos M) h₂)

/-- Only the distance to the outside mass has a positive lower bound. -/
structure Band (M : Masses) (L : ℝ) (P : Triple3) : Prop where
  small : innerRadius P ≤ L
  outside : heavy M*L < outerRadius M P

namespace Band
variable (hw : Band M L P)
include hw

lemma nonneg : 0 ≤ L := (norm_nonneg _).trans hw.small

lemma radius : 0 < outerRadius M P :=
  (mul_nonneg (heavy_pos M).le hw.nonneg).trans_lt hw.outside

lemma clear : outerRadius M P - heavy M*L ≤ separation P := by
  have h₁ := norm_sub_le (P.1-P.2.1) (right M • pair P)
  have h₂ := norm_sub_le (P.1-P.2.2) ((-left M) • pair P)
  change ‖Flyout.offset M P‖ ≤ ‖P.1-P.2.1‖ + ‖right M • pair P‖ at h₁
  rw [norm_smul,Real.norm_of_nonneg (right_pos M).le,norm_sub_rev P.1 P.2.1] at h₁
  rw [Flyout.second,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (left_pos M)] at h₂
  rw [←Flyout.second,norm_sub_rev P.1 P.2.2] at h₂
  have hh := heavy_pos M
  have hu : right M * ‖pair P‖ ≤ heavy M * L :=
    mul_le_mul (le_max_right _ _) hw.small (norm_nonneg _) hh.le
  have hv : left M * ‖pair P‖ ≤ heavy M * L :=
    mul_le_mul (le_max_left _ _) hw.small (norm_nonneg _) hh.le
  unfold outerRadius
  exact le_min (by linarith only [hu,h₁]) (by linarith only [hv,h₂])

lemma far : 0 < separation P := (sub_pos.mpr hw.outside).trans_le hw.clear

lemma ordinary (hi : 0 < innerRadius P) : Sundman.ordinary P := by
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hw.far
  exact (ordinary_edges P).mpr
    ⟨norm_pos_iff.mp hb,norm_pos_iff.mp hi,norm_pos_iff.mp (by rw [norm_sub_rev];exact hc)⟩

end Band

end Tidal.Endpoint

end ThreeBody.Space
