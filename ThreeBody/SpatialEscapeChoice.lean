module

public import ThreeBody.SpatialEscapeOptimum

/-! # One length suffices at any physical observation, including inner contact -/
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

def Optimized (M : Masses) (e : ℝ) (f : ℝ → Triple3) (T : ℝ) :=
  Certificate M e (optimal M e (rho M f T)) f T

/-- A lower cutoff on the trial lengths does not spoil minimization.
If the true pair separation were on the rising side, the measured
energy would already exclude success at every greater length. -/
theorem Certificate.best (c₀ : Certificate M e L f T) (ht : Physical M e f T) :
    Optimized M e f T := by
  have hR : 0 < rho M f T := c₀.initial.radius
  obtain ⟨h₁,h₂⟩ := admissible M e hR
  obtain ⟨hi,ho,hu,hv⟩ := test_iff.mp c₀
  have hg := (minimizes hR c₀.length ho e).trans_lt hv
  refine test_iff.mpr ⟨?_,h₂,hu,hg⟩
  by_contra! hx
  have hl := h₁.trans_le hx
  have hn := (mul_le_mul_of_nonneg_left hi.le (heavy_pos M).le).trans_lt ho
  have hw : Band M (innerRadius (f T)) (f T) := ⟨le_rfl,hn⟩
  have hh := (right_branch hR hx hi.le ho).trans_lt hv
  have hc := (threshold_lower _ _ _ _).2.trans_lt hh
  unfold cost scale at hc
  have hb : e + pairProduct M / innerRadius (f T) <
      outerMass M * score M (innerRadius (f T)) f T / 2 := by
    unfold score spare
    linarith only [hc]
  exact (hw.cannot_reach ht hl hb).false

theorem optimized_iff (ht : Physical M e f T) :
    Optimized M e f T ↔ ∃ L, Certificate M e L f T :=
  ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => h.best ht⟩

theorem Optimized.future (i : Optimized M e f T) (H : MaximalFlight M Q V D f)
    (ht : T ∈ D) (he : M.energyOf Q V = e) :
    ∃ v, v^2 = score M (optimal M e (rho M f T)) f T ∧
      Exit M D f T (optimal M e (rho M f T)) v := by
  subst e
  exact Certificate.exit i (Ejection.journey H) ht

end Tidal.Endpoint

end ThreeBody.Space
