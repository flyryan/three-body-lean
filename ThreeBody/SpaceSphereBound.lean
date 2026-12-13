module

public import ThreeBody.SpaceSphereData

/-! # The normalization places every lifted state on the unit sphere -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma sizeSq_eq (p : Phase) : sizeSq p = dot p p := by
  simp only [sizeSq,R,r₁,r₂,r₃,dot,real_inner_self_eq_norm_sq]

lemma dot_smul (a b : ℝ) (p q : Phase) : dot (a • p) (b • q) = a*b*dot p q := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  ring

lemma sizeSq_smul (a : ℝ) (p : Phase) : sizeSq (a • p) = a^2*sizeSq p := by
  rw [sizeSq_eq,dot_smul,pow_two,sizeSq_eq]

lemma height_identity (p : Phase) (t : ℝ) :
    height p t ^ 2 * (1 + sizeSq p + t^2) = 1 := by
  have h := lt_of_lt_of_le zero_lt_one (height_denom p t)
  rw [height,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem pack_unit (p : Phase) (t : ℝ) :
    (height p t)^2 + sizeSq (pack p t).1 + (pack p t).2.1^2 = 1 := by
  rw [pack,sizeSq_smul]
  convert! height_identity p t using 1
  ring

theorem pack_norm (p : Phase) (t : ℝ) : ‖pack p t‖ ≤ 1 := by
  have h := pack_unit p t
  have hs := sizeSq_nonneg (pack p t).1
  have ha := norm_square_le (pack p t).1
  have hh := height_le p t
  have hh' := height_pos p t
  rw [Prod.norm_def,max_le_iff]
  refine ⟨?_,?_⟩
  · nlinarith only [h,ha,sq_nonneg (height p t),sq_nonneg (pack p t).2.1]
  rw [Prod.norm_def,max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    nlinarith only [h,hs,sq_abs (pack p t).2.1,sq_nonneg (height p t)]
  · change ‖height p t‖ ≤ 1
    rwa [Real.norm_eq_abs,abs_of_pos hh']

lemma height_continuous : Continuous (fun v : Phase × ℝ => height v.1 v.2) := by
  have hq : Continuous sizeSq :=
    continuous_iff_continuousAt.mpr fun p => (sizeSq_smooth p).continuousAt
  unfold height
  apply Continuous.inv₀
  · fun_prop
  intro v
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (height_denom _ _))).ne'

lemma pack_continuous : Continuous (fun v : Phase × ℝ => pack v.1 v.2) :=
  (height_continuous.smul continuous_fst).prodMk
    ((height_continuous.mul continuous_snd).prodMk height_continuous)

end ThreeBody.Space
