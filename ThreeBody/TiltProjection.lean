module

public import ThreeBody.TiltRemote

/-! # Each outer side is the sum of a Jacobi vector and a known share of the inner one -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

def shareL (M : Masses) := M.m₃ / combined M
def shareR (M : Masses) := -M.m₂ / combined M

lemma shares (M : Masses) : shareL M + shareR M = asymmetry M := by
  rw [shareL,shareR,asymmetry,← add_div,sub_eq_add_neg]

lemma jacobi_left (M : Masses) (Q : Bodies E) :
    combined M • (Q.1-Q.2.1) = y M Q + (shareL M * combined M) • x Q := by
  rw [shareL,div_mul_cancel₀ _ (combined_pos M).ne',y,sub_add_cancel]
  rfl

lemma jacobi_right (M : Masses) (Q : Bodies E) :
    combined M • (Q.1-Q.2.2) = y M Q + (shareR M * combined M) • x Q := by
  rw [shareR,div_mul_cancel₀ _ (combined_pos M).ne',y]
  unfold x rightGap combined
  module

lemma side_square (M : Masses) (hq : triangle Q) (e : ℝ) {V : E}
    (he : combined M • V = y M Q + (b * combined M) • x Q) :
    (e * ‖V‖)^2 = (e * radius M Q)^2 +
      e * (2 * b * (e * radius M Q) * ‖x Q‖ * cosine M Q + b^2 * e * ‖x Q‖^2) := by
  have hh := congrArg (fun z : E => ‖z‖^2) he
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (x Q) (y M Q),dot_eq M hq,← mu_radius] at hh
  apply mul_left_cancel₀ (sq_pos_of_pos (combined_pos M)).ne'
  linear_combination e^2 * hh

lemma left_square (M : Masses) (hq : triangle Q) (e : ℝ) :
    (e * left Q)^2 = (e * radius M Q)^2 +
      e * (2 * shareL M * (e * radius M Q) * ‖x Q‖ * cosine M Q +
        shareL M ^2 * e * ‖x Q‖^2) := by
  rw [left,norm_sub_rev]
  exact side_square M hq e (jacobi_left M Q)

lemma right_square (M : Masses) (hq : triangle Q) (e : ℝ) :
    (e * right Q)^2 = (e * radius M Q)^2 +
      e * (2 * shareR M * (e * radius M Q) * ‖x Q‖ * cosine M Q +
        shareR M ^2 * e * ‖x Q‖^2) := by
  rw [right,norm_sub_rev]
  exact side_square M hq e (jacobi_right M Q)

end Far

end ThreeBody.Release
