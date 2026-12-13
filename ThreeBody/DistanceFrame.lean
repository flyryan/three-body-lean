module

public import ThreeBody.BrakeMap
public import ThreeBody.ShapeReference

/-! # A continuous placement of noncollinear labeled lengths in a fixed plane -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

structure Axes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  u : E
  w : E
  hu : ‖u‖ = 1
  hw : ‖w‖ = 1
  perp : ⟪u,w⟫ = 0

theorem axes_of_triangle (h : triangle Q) : Nonempty (Axes E) := by
  obtain ⟨ha,z,hz,ho⟩ := Variational.independent.perp h
  refine ⟨‖leftGap Q‖⁻¹ • leftGap Q,‖z‖⁻¹ • z,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']
  simp only [real_inner_smul_left,real_inner_smul_right,ho,mul_zero]

def along (s : Triple) := (s.2.2^2-s.1^2-s.2.1^2)/(2*s.1)
def across (s : Triple) := √(s.2.1^2-along s^2)

theorem along_actual (Q : Bodies E) : along (distances Q) =
    ⟪leftGap Q,rightGap Q⟫/‖leftGap Q‖ := by
  simp only [along,distances,← gap_sum,norm_add_sq_real]
  ring

theorem across_sq (h : triangle Q) :
    across (distances Q)^2 = ‖rightGap Q‖^2-along (distances Q)^2 := by
  have ha : 0 < ‖leftGap Q‖ := (Variational.independent.perp h).1
  rw [across]
  apply sq_sqrt
  rw [along_actual,div_pow,sub_nonneg,div_le_iff₀ (sq_pos_of_pos ha)]
  simp only [distances]
  unfold triangle Variational.independent at h
  linarith only [h]

namespace Axes
variable (A : Axes E)

def render (s : Triple) : Bodies E :=
  (0,s.1 • A.u,s.1 • A.u + (along s • A.u + across s • A.w))

theorem continuous (h : triangle Q) : ContinuousAt A.render (distances Q) := by
  have hp : 2*(distances Q).1 ≠ 0 := (mul_pos (by norm_num) (Variational.independent.perp h).1).ne'
  have hc : ContinuousAt along (distances Q) := by
    unfold along
    apply ContinuousAt.div <;> first | exact hp | fun_prop
  unfold render across
  fun_prop

theorem actual (h : triangle Q) : SameDistances (A.render (distances Q)) Q := by
  have ha : 0 < ‖leftGap Q‖ := (Variational.independent.perp h).1
  have h₁ : leftGap (A.render (distances Q)) = ‖leftGap Q‖ • A.u := by
    simp only [render,leftGap,distances,sub_zero]
  have h₂ : rightGap (A.render (distances Q)) =
      along (distances Q) • A.u + across (distances Q) • A.w := by
    simp only [render,rightGap,add_sub_cancel_left]
  have he : ‖leftGap (A.render (distances Q))‖ = ‖leftGap Q‖ := by
    rw [h₁,norm_smul,Real.norm_eq_abs,abs_of_pos ha,A.hu,mul_one]
  have hf : ‖rightGap (A.render (distances Q))‖ = ‖rightGap Q‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [h₂,norm_add_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
      real_inner_smul_left,A.hu,A.hw,A.perp]
    linarith only [across_sq h]
  have hi : ⟪leftGap (A.render (distances Q)),rightGap (A.render (distances Q))⟫ =
      ⟪leftGap Q,rightGap Q⟫ := by
    rw [h₁,h₂,real_inner_smul_left,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,A.perp,real_inner_self_eq_norm_sq,A.hu,along_actual,mul_zero,add_zero]
    field_simp
  refine ⟨he,hf,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [← gap_sum,← gap_sum,norm_add_sq_real,norm_add_sq_real,hi,he,hf]

end Axes

end ThreeBody.Release
