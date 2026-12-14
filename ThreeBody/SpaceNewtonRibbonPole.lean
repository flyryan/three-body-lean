module

public import ThreeBody.SpaceNewtonRibbonDrive

/-! # Control an inverse-cube force by three quadratic residuals -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}

variable {D₀ r b₀' c₀ ε : ℝ}

lemma distance_error (hd : 0 < d) (hp : d ≤ D₀) (he : |‖u‖^2-D₀^2| ≤ ε) :
    |‖u‖-D₀| ≤ ε / d := by
  rw [le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left (show d ≤ ‖u‖+D₀ by linarith [norm_nonneg u])
    (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ ‖u‖+D₀ by linarith [norm_nonneg u]),← abs_mul,
    show (‖u‖-D₀)*(‖u‖+D₀) = ‖u‖^2-D₀^2 by ring]
  exact he

lemma replace_radius {y : ℝ} (he : |r-D₀| ≤ ε/d) (hb : |b₀'| ≤ 1)
    (hd : |D₀*b₀'-y| ≤ ε) : |r*b₀'-y| ≤ ε + ε/d := by
  rw [show r*b₀'-y = D₀*b₀'-y+(r-D₀)*b₀' by ring]
  refine (abs_add_le _ _).trans (add_le_add hd ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans he

def charge (ε d : ℚ) : ℚ := (ε + ε/d) + ((ε + ε/d)/d)*(1+1/d)

lemma pole_error (hd : 0 < d) (hr : d ≤ ‖u‖) (hh : |h| ≤ 1)
    (he : |‖u‖-D₀| ≤ ε/d) (hb : |b₀'| ≤ 1) (hc : |c₀| ≤ 1)
    (hv : |D₀*b₀'-h| ≤ ε) (hw : |D₀*c₀-b₀'^2| ≤ ε) :
    ‖h^2 • pull u - c₀ • u‖ ≤ (ε + ε/d) + ((ε + ε/d)/d)*(1+1/d) := by
  have hpos := hd.trans_le hr
  have hv' := replace_radius he hb hv
  have hw' := replace_radius he hc hw
  have hε : 0 ≤ ε := (abs_nonneg _).trans hv
  have h₁ : |b₀'-h/‖u‖| ≤ (ε + ε/d)/d := by
    rw [show b₀'-h/‖u‖ = (‖u‖*b₀'-h)/‖u‖ by field_simp,
      abs_div,abs_of_pos hpos]
    exact div_le_div₀ (by positivity) hv' hd hr
  have h₂ : |b₀'+h/‖u‖| ≤ 1+1/d := by
    refine (abs_add_le _ _).trans (add_le_add hb ?_)
    rw [abs_div,abs_of_pos hpos]
    exact div_le_div₀ (by norm_num) hh hd hr
  have h₃ := (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
  rw [← abs_mul,show (b₀'-h/‖u‖)*(b₀'+h/‖u‖) = b₀'^2-(h/‖u‖)^2 by ring] at h₃
  have h₄ := (abs_sub_le (‖u‖*c₀) (b₀'^2) ((h/‖u‖)^2)).trans (add_le_add hw' h₃)
  rw [pull,smul_smul,←sub_smul,norm_smul,Real.norm_eq_abs]
  have key : |h^2 * (‖u‖^3)⁻¹ - c₀| * ‖u‖ = |(h/‖u‖)^2 - ‖u‖*c₀| := by
    rw [← show (h^2 * (‖u‖^3)⁻¹ - c₀)*‖u‖ = (h/‖u‖)^2 - ‖u‖*c₀ by field_simp,
      abs_mul,abs_of_nonneg (norm_nonneg u)]
  rw [key,abs_sub_comm]
  exact h₄

lemma norm_gap (r d ε : ℝ) (hd : 0 < d) (he : |r| ≤ ε) : |r/d| ≤ ε/d := by
  rw [abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right he hd.le

lemma scaled_test {L : Layout} {f : Code} (hr : 0 < R) (hp : 0 < L.bits)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) (hs : Code.Says L.bits L.stride x t f y)
    (ha : L.accepts f = true) (he : y = (R:ℝ)^2*z) : |z| ≤ L.error R := by
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hh := Layout.ok hs hp ha hx ht
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  rw [Layout.error_eq,le_div_iff₀ (by positivity),mul_comm]
  exact hh

end Ribbon

end Newton

end ThreeBody.Space
