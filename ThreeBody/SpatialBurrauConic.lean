module

public import ThreeBody.SpatialBurrauRobust

/-! # Instantaneous orbital elements of the bound pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- Specific angular momentum, as a vector rather than its third component. -/
def moment (x y : E) : E :=
  !₂[x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

/-- Eccentricity vector for the pair with gravitational parameter 4+5. -/
def ecc (x y : E) : E :=
  (‖y‖^2/9 - 1/‖x‖) • x - (⟪x,y⟫/9) • y

lemma moment_norm (x y : E) :
    ‖moment x y‖^2 = ‖x‖^2*‖y‖^2-⟪x,y⟫^2 := by
  simp [norm3,dot3,moment]
  ring

lemma moment_le (x y : E) : ‖moment x y‖ ≤ ‖x‖*‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [moment_norm,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma moment_perp (x y : E) : ⟪moment x y,x⟫ = 0 ∧ ⟪moment x y,y⟫ = 0 := by
  constructor <;> simp [moment,dot3] <;> ring

lemma moment_ecc (x y : E) : ⟪moment x y,ecc x y⟫ = 0 := by
  rw [ecc,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    (moment_perp x y).1,(moment_perp x y).2]
  ring

/-- The instantaneous position lies on its osculating conic. -/
lemma on_conic (hx : 0 < ‖x‖) (y : E) :
    ‖x‖ + ⟪ecc x y,x⟫ = ‖moment x y‖^2/9 := by
  rw [ecc,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm x y,moment_norm]
  field_simp
  ring

lemma ecc_energy (hx : 0 < ‖pair P‖) (Z : Triple3) :
    ‖ecc (pair P) (pair Z)‖^2 =
      1 + binaryEnergy P Z * ‖moment (pair P) (pair Z)‖^2/90 := by
  rw [ecc,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    binaryEnergy,moment_norm]
  field_simp
  ring

end Burrau

end ThreeBody.Space
