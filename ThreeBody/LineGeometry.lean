module

public import ThreeBody.ReleaseWindow

/-! # The longest side identifies the middle body at a regular lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def Middle (Q : Bodies E) := ∃ k : ℝ, 0 < k ∧ rightGap Q = k • leftGap Q

theorem line_inner {u w : E} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖)
    (he : ‖u‖^2 * ‖w‖^2 - ⟪u,w⟫^2 = 0)
    (ha : ‖u‖^2 ≤ ‖u+w‖^2) (hb : ‖w‖^2 ≤ ‖u+w‖^2) : 0 < ⟪u,w⟫ := by
  rw [norm_add_sq_real] at ha hb
  by_contra! h
  have hp : 0 < ‖u‖^2 * ‖w‖^2 := mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hw)
  have hh : 0 ≤ -2 * ⟪u,w⟫ := by linarith
  have hx : -2 * ⟪u,w⟫ ≤ ‖u‖^2 := by linarith
  have hy : -2 * ⟪u,w⟫ ≤ ‖w‖^2 := by linarith
  nlinarith only [hp,he,mul_le_mul hx hy hh (sq_nonneg _)]

theorem same_ray {u w : E} (hu : 0 < ‖u‖) (hh : 0 < ⟪u,w⟫)
    (he : ‖u‖^2 * ‖w‖^2 - ⟪u,w⟫^2 = 0) : ∃ k : ℝ, 0 < k ∧ w = k • u := by
  refine ⟨⟪u,w⟫/‖u‖^2,div_pos hh (sq_pos_of_pos hu),sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm w u]
  field_simp
  rw [real_inner_comm u w]
  nlinarith only [he]

theorem middle_of_largest (ho : Sundman.ordinary Q) (he : area (Q,V) = 0)
    (ha : d12 Q ≤ d13 Q) (hb : d23 Q ≤ d13 Q) :
    Middle Q ∧ d12 Q < d13 Q ∧ d23 Q < d13 Q := by
  unfold d13 at *
  rw [← gap_sum] at *
  have hh := line_inner ho.1 ho.2.1 he ha hb
  refine ⟨same_ray ho.1 hh he,?_⟩
  change ‖leftGap Q‖^2 < _ ∧ ‖rightGap Q‖^2 < _
  rw [norm_add_sq_real]
  constructor <;> nlinarith only [hh,sq_nonneg ‖leftGap Q‖,sq_nonneg ‖rightGap Q‖]

end ThreeBody.Release
