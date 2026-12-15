module

public import ThreeBody.SpatialKeplerEnergy

/-! # An orthonormal frame for the instantaneous binary -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

/-- The spatial parts U,V and two scalar components p,q together form
an orthonormal pair in four real dimensions. -/
structure Frame (U V : E) (p q : ℝ) : Prop where
  first : ‖U‖^2 + p^2 = 1
  second : ‖V‖^2 + q^2 = 1
  perp : ⟪U,V⟫ + p*q = 0

/-- A bound state of the pair under the instantaneous Kepler energy. -/
structure BoundState (k : ℝ) (x y : E) : Prop where
  gravity : 0 < k
  pos : 0 < ‖x‖
  energy : 0 < 2*k/‖x‖ - ‖y‖^2

def root (k : ℝ) (x y : E) := √(2*k/‖x‖ - ‖y‖^2)
def freq (k : ℝ) (x y : E) := root k x y ^ 3 / k
def omega (k : ℝ) (x y : E) := root k x y / ‖x‖
def eccS (k : ℝ) (x y : E) := root k x y*⟪x,y⟫/k
def eccC (k : ℝ) (x y : E) := 1 - root k x y^2 * ‖x‖/k
def axisU (k : ℝ) (x y : E) := (1/‖x‖) • x - (⟪x,y⟫/k) • y
def axisV (k : ℝ) (x y : E) := (root k x y*‖x‖/k) • y

lemma BoundState.sq (h : BoundState k x y) :
    root k x y ^2 = 2*k/‖x‖ - ‖y‖^2 := Real.sq_sqrt h.energy.le

lemma BoundState.positive (h : BoundState k x y) : 0 < root k x y :=
  Real.sqrt_pos.mpr h.energy

lemma BoundState.identity (h : BoundState k x y) :
    (root k x y^2+‖y‖^2)*‖x‖ = 2*k := by
  rw [h.sq,sub_add_cancel,div_mul_cancel₀ _ h.pos.ne']

lemma BoundState.frame (h : BoundState k x y) :
    Frame (axisU k x y) (axisV k x y) (eccS k x y) (eccC k x y) := by
  have hp := h.pos
  have hk := h.gravity
  constructor
  · rw [axisU,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    simp only [eccS,div_pow,mul_pow,h.sq]
    field_simp
    ring
  · rw [axisV,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,eccC]
    field_simp
    linear_combination (root k x y^2*‖x‖)*h.identity
  rw [axisU,axisV,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,eccS,eccC,h.sq]
  field_simp
  ring

lemma BoundState.eccentricity (h : BoundState k x y) :
    eccS k x y ^ 2 + eccC k x y ^ 2 + (root k x y * ‖moment x y‖/k)^2 = 1 := by
  have hk := h.gravity
  rw [eccS,eccC,div_pow,div_pow,mul_pow,mul_pow,moment_norm]
  field_simp
  linear_combination (root k x y^2 * ‖x‖) * h.identity

lemma Frame.bounds {A B : E} {p q : ℝ} (h : Frame A B p q) :
    ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ |p| ≤ 1 ∧ |q| ≤ 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by norm_num)
  · linarith only [h.first,sq_nonneg p]
  · linarith only [h.second,sq_nonneg q]
  · rw [sq_abs]; linarith only [h.first,sq_nonneg ‖A‖]
  rw [sq_abs]; linarith only [h.second,sq_nonneg ‖B‖]

end Tidal.Scattering

end ThreeBody.Space
