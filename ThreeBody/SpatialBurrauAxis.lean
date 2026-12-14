module

public import ThreeBody.SpatialBurrauAnomalyBounds

/-! # A normalized horizontal direction and its transverse speed -/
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

variable {A L : E}

namespace Anomaly
variable {u v : ℝ → E} {N : E}

/-- The horizontal unit vector across the requested bearing. -/
def axis (L : E) : E :=
  (1/√(horiz L L)) • !₂[-L 1, L 0, (0:ℝ)]

lemma axis_proj (L x : E) :
    ⟪axis L,x⟫ = det L x / √(horiz L L) := by
  rw [axis,real_inner_smul_left]
  simp [dot3,det]
  ring

lemma axis_norm (hk : 0 < horiz L L) : ‖axis L‖ = 1 := by
  have hp := Real.sqrt_pos.mpr hk
  have he : ‖axis L‖^2 = 1^2 := by
    rw [axis,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hk.le]
    simp [norm3]
    field_simp
    unfold horiz
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp he

lemma axis_cross (hk : 0 < horiz L L) (x y : E) :
    (det x y)^2 ≤ ‖⟪axis L,x⟫ • y-⟪axis L,y⟫ • x‖^2 := by
  have hp := Real.sqrt_pos.mpr hk
  let v := ⟪axis L,x⟫ • y-⟪axis L,y⟫ • x
  have h (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      v i = -det x y * L i / √(horiz L L) := by
    dsimp only [v]
    rw [axis_proj,axis_proj,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,
      smul_eq_mul,smul_eq_mul]
    rcases hi with rfl|rfl <;> unfold det <;> ring
  change _ ≤ ‖v‖^2
  rw [norm3,h 0 (.inl rfl),h 1 (.inr rfl)]
  have h₂ : (-det x y * L 0/√(horiz L L))^2 +
      (-det x y * L 1/√(horiz L L))^2 = det x y ^ 2 := by
    rw [div_pow,div_pow,Real.sq_sqrt hk.le]
    field_simp
    unfold horiz
    ring
  linarith only [h₂,sq_nonneg (v 2)]

end Anomaly

end Burrau

end ThreeBody.Space
