module

public import ThreeBody.SpatialEscapeBounds

/-! # Attaining both endpoint bounds with one placement -/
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

lemma scaled_unit (hu : ‖U‖ = 1) (hr : 0 ≤ r) : ‖r • U‖ = r := by
  rw [norm_smul,Real.norm_of_nonneg hr,hu,mul_one]

lemma unit_pull (hu : ‖U‖ = 1) (hr : 0 < r) : pull (r • U) = (1/r^2) • U := by
  rw [pull,scaled_unit hu hr.le,smul_smul]
  congr 1
  field_simp

/-- The extremal arrangement realizes both values simultaneously,
including the norm of the vector sum of the two forces. -/
theorem simultaneous (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ L) (hn : b*L < R)
    (hu : ‖U‖ = 1) :
    let x := R • U
    let y := (-L) • U
    ‖x‖ = R ∧ ‖y‖ = L ∧
    a/‖x+b • y‖ + b/‖x-a • y‖ = work a b R L ∧
    ‖a • pull (x+b • y) + b • pull (x-a • y)‖ = field a b R L := by
  have hR := (mul_nonneg hb.le hl).trans_lt hn
  obtain ⟨h₁,h₂,_⟩ := point_pos ha hb hl hn
  dsimp only
  refine ⟨scaled_unit hu hR.le,by rw [neg_smul,norm_neg,scaled_unit hu hl],?_⟩
  rw [show R • U + b • (-L) • U = (R-b*L) • U by module,
      show R • U - a • (-L) • U = (R+a*L) • U by module]
  rw [scaled_unit hu h₁.le,scaled_unit hu h₂.le,unit_pull hu h₁,unit_pull hu h₂,
    smul_smul,smul_smul,←add_smul,scaled_unit hu (by positivity)]
  exact ⟨rfl,by unfold field; ring⟩

end Tidal.Endpoint

end ThreeBody.Space
