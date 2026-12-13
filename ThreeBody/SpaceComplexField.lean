module

public import ThreeBody.SpaceComplexLipschitz
public import ThreeBody.SpaceMajorField

/-! # A controlled holomorphic vector field in a tube about the unit real ball -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {A : Sphere [×8]→L[ℝ] Sphere} {B : Sphere [×10]→L[ℝ] Sphere}
  {K : ℝ}

def complexField (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere)
    (z : ComplexState) :=
  complexForm A (fun _ => z) + complexForm B (fun _ => z)

lemma complexField_smooth (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere) :
    ContDiff ℂ 1 (complexField A B) :=
  (complexForm_smooth A).add (complexForm_smooth B)

lemma complexField_real {M : Masses} {e : ℝ}
    (h : ∀ v : Sphere, sphereField M e v = A (fun _ => v) + B (fun _ => v)) (v : Sphere) :
    complexField A B (encode v) = encode (sphereField M e v) := by
  rw [complexField, complexForm_diag, complexForm_diag, extendForm_real, extendForm_real,
    h, map_add]

lemma complexField_norm (ha : ‖A‖ ≤ 12*K) (hb : ‖B‖ ≤ 39*K)
    {z : ComplexState} (hz : splitSize z ≤ 9/8) :
    ‖complexField A B z‖ ≤ 160*K := by
  unfold complexField
  refine ((norm_add_le _ _).trans (add_le_add
    (complexForm_power ha hz) (complexForm_power hb hz))).trans ?_
  have hn := (norm_nonneg A).trans ha
  linarith

lemma complexField_lip (ha : ‖A‖ ≤ 12*K) (hb : ‖B‖ ≤ 39*K)
    {z w : ComplexState} (hz : splitSize z ≤ 9/8) (hw : splitSize w ≤ 9/8) :
    ‖complexField A B z - complexField A B w‖ ≤ (5379*K) * ‖z-w‖ := by
  unfold complexField
  rw [add_sub_add_comm]
  refine ((norm_add_le _ _).trans (add_le_add
    (complexForm_lip ha hz hw) (complexForm_lip hb hz hw))).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hn := (norm_nonneg A).trans ha
  norm_num
  linarith

/-- Recenter about the real state before complexifying the deviations.
This avoids raising a dimension-dependent bound for the real state to
the tenth power. -/
def around (x z : ComplexState) : ComplexState := x + (1/64:ℂ) • z

lemma around_zero (x : ComplexState) : around x 0 = x := by simp [around]

lemma around_size {v : Sphere} (hv : ‖v‖ ≤ 1) {z : ComplexState} (hz : ‖z‖ ≤ 2) :
    splitSize (around (encode v) z) ≤ 9/8 := by
  refine (splitSize_add _ _).trans ((add_le_add (le_of_eq (splitSize_real v))
    (splitSize_le _)).trans ?_)
  rw [norm_smul]
  norm_num
  linarith

lemma around_dist (x z w : ComplexState) :
    ‖around x z - around x w‖ = (1/64:ℝ) * ‖z-w‖ := by
  rw [around,around,add_sub_add_left_eq_sub,← smul_sub,norm_smul]
  norm_num

lemma around_norm {x z : ComplexState} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 2) :
    ‖around x z‖ ≤ 33/32 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  norm_num
  linarith

end ThreeBody.Space
