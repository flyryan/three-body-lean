module

public import ThreeBody.SpaceNewtonBurrauVectors

/-! # Elementary norm, radial and signed area bounds at departure. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Burrau
open Search Enclosures
variable {L : Law} {δ γ d₀ : ℚ} {B₀ B₁ B₂ : Box} {g : Panel} {gs : List Panel}

variable {x₀ y₀ u₀ v₀ : E}

lemma pair_control (hq : Position x₀ y₀) :
    0 < ‖x₀‖ ∧ ‖x₀‖ < 2 := by
  obtain ⟨a,b⟩ := hq.x0
  obtain ⟨c,d⟩ := hq.x1
  constructor
  · have he : |x₀ 0| ≤ ‖x₀‖ := PiLp.norm_apply_le x₀ 0
    linarith only [b,neg_le_abs (x₀ 0),he]
  have he := norm_le_abs x₀
  rw [abs_of_neg (by linarith : x₀ 0 < 0),abs_of_pos (by linarith : 0 < x₀ 1)] at he
  linarith only [a,d,he,hq.x2]

lemma outer_control (hq : Position x₀ y₀) :
    32 ≤ ‖y₀‖ ∧ ‖y₀‖ ≤ 34 := by
  obtain ⟨a,b⟩ := hq.y0
  obtain ⟨c,d⟩ := hq.y1
  have e : 0 ≤ y₀ 0 := by linarith
  have f : 0 ≤ y₀ 1 := by linarith
  constructor
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [norm3]
    linarith only [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 10) e |>.mpr a,
      sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 31) f |>.mpr c,sq_nonneg (y₀ 2)]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm3]
    have g := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hq.y2
    rw [sq_abs] at g
    linarith only [(sq_le_sq₀ e (by norm_num)).mpr b,(sq_le_sq₀ f (by norm_num)).mpr d,g]

lemma outward (hq : Position x₀ y₀) (hv : Velocity u₀ v₀) :
    2*‖y₀‖ ≤ ⟪y₀,v₀⟫ := by
  have a := mul_le_mul hq.y0.1 hv.v0 (by norm_num) (by linarith [hq.y0.1])
  have b := mul_le_mul hq.y1.1 hv.v1 (by norm_num) (by linarith [hq.y1.1])
  have c := mul_le_mul hq.y2 hv.v2 (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at c
  rw [dot3]
  linarith only [a,b,(abs_le.mp c).1,(outer_control hq).2]

lemma turning (hq : Position x₀ y₀) (hv : Velocity u₀ v₀) :
    1/4 ≤ |x₀ 0*u₀ 1 - x₀ 1*u₀ 0| := by
  have a := mul_le_mul (neg_le_neg hq.x0.2) hv.u1.1 (by norm_num)
    (by linarith [hq.x0.2])
  have b := mul_le_mul hq.x1.2 (neg_le_neg hv.u0.1) (by linarith [hv.u0.2]) (by norm_num)
  exact le_trans (by linarith only [a,b]) (neg_le_abs _)

end Burrau

end Newton

end ThreeBody.Space
