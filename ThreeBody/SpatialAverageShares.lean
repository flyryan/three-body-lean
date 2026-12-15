module

public import ThreeBody.SpatialAverageScale

/-! # Dimensionless bounds for the pair, the escaping body and the limiting angle -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (Layout Shot total)
open BoundedPair (binding binding_pos)
open Shooting.Tilt (axis axis_norm)
variable {A : Layout M} {H W d : E} {j l θ p : ℝ} {ξ : ℂ}
open Shooting.Inclined (volume pole)
open Shooting (planar)

/-- Dimensionless inner binding and departure speed squared, normalized
by the binding energy at the initial pair separation a. -/
def innerShare (M : Masses) (a l : ℝ) := innerMass M*l^2 / (binding M/a)
def outerShare (M : Masses) (a : ℝ) (W : E) := outerMass M*‖W‖^2 / (binding M/a)
def shapeShare (W d : E) := ⟪d,W⟫ * ‖moment d W‖ / ‖W‖^2

variable (g : Shot A p H ξ D f)
include g

lemma shares (he : M.energyOf A.points (A.launch p H ξ) = e)
    (hs : |e| ≤ A.budget/4) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hb : innerMass M*l^2 = outerMass M*‖W‖^2 - 2*e) :
    (9/5 ≤ innerShare M A.a l ∧ innerShare M A.a l ≤ 11/5) ∧
    (13/10 ≤ outerShare M A.a W ∧ outerShare M A.a W ≤ 27/10) := by
  obtain ⟨ha,hc⟩ := initial_scale g he
  obtain ⟨hl,hr⟩ := correction_ratio g hW
  obtain ⟨ht,hu⟩ := abs_le.mp hs
  change (9/5 ≤ _ / A.budget ∧ _ / A.budget ≤ 11/5) ∧
      (13/10 ≤ _ / A.budget ∧ _ / A.budget ≤ 27/10)
  rw [le_div_iff₀ A.surplus,div_le_iff₀ A.surplus,le_div_iff₀ A.surplus,
    div_le_iff₀ A.surplus]
  exact ⟨⟨by linarith only [ha,hl,hb,hu,A.surplus],by linarith only [hc,hr,hb,hu,A.surplus]⟩,
    by linarith only [ha,hl,ht,A.surplus],by linarith only [hc,hr,hu,A.surplus]⟩

lemma angular_share (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hd : ‖d‖ = 1) (hb : 2/5*p < ⟪d,W⟫) (hc : 3/5*p < moment d W 2) :
    1/5 ≤ shapeShare W d ∧ shapeShare W d ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := speed_ratio g hW
  have hp := A.hb.trans_le g.fast
  have hw := lt_of_lt_of_le (by positivity) hl
  rw [shapeShare,le_div_iff₀ (sq_pos_of_pos hw),div_le_iff₀ (sq_pos_of_pos hw)]
  constructor
  · have ht := hc.trans_le ((le_abs_self _).trans (Shooting.component _ 2))
    have hy := mul_le_mul hb.le ht.le (by positivity) ((by positivity : 0 < 2/5*p).trans hb).le
    linarith only [hy,pow_le_pow_left₀ hw.le hr 2,sq_nonneg p]
  have hf := moment_norm d W
  rw [hd] at hf
  linarith only [hf,sq_nonneg (‖moment d W‖-⟪d,W⟫)]

end Tidal.Average

end ThreeBody.Space
