module

public import ThreeBody.SpaceNewtonTransportNonlinear

/-! # Verifying the first variation with two polynomial residuals per edge. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}

lemma projection_eq (hu : 0 < ‖u‖) (v : E) (a b : ℝ) :
    (‖u‖^2:ℝ) • (variation u v - (a • v + b • u)) =
    ((‖u‖^3)⁻¹-a) • ((‖u‖^2:ℝ) • v - (3*⟪u,v⟫) • u) -
      (‖u‖^2*b+3*a*⟪u,v⟫) • u := by
  have e : ‖u‖^2*(3*⟪u,v⟫/‖u‖^5) = (‖u‖^3)⁻¹*(3*⟪u,v⟫) := by field_simp
  rw [variation,smul_sub,smul_sub,smul_smul,smul_smul,e]
  module

lemma projection_estimate (hd : 0 < d) (hu : d ≤ ‖u‖)
    (hv : ‖v‖ ≤ ρ) (ha : ‖pull u - x • u‖ ≤ α)
    (hb : |‖u‖^2*y + 3*x*⟪u,v⟫| ≤ β) :
    ‖variation u v - (x • v + y • u)‖ ≤ (2*ρ*α+β)/d := by
  have hp := hd.trans_le hu
  have hw := norm_sub_le (((‖u‖^3)⁻¹-x) • ((‖u‖^2:ℝ) • v - (3*⟪u,v⟫) • u))
    ((‖u‖^2*y+3*x*⟪u,v⟫) • u)
  rw [←projection_eq hp,norm_smul,Real.norm_of_nonneg (sq_nonneg _),norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs] at hw
  rw [pull,←sub_smul,norm_smul,Real.norm_eq_abs] at ha
  have hn := (norm_nonneg v).trans hv
  have hm := (orthogonal_bound u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (sq_nonneg _))
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (hw.trans ?_)
  · rw [mul_assoc,sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hp.le)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw [add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hb hp.le)
  refine (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans ?_
  have he := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*ρ*‖u‖ by positivity)
  linarith only [he]

end Transport

end Newton

end ThreeBody.Space
