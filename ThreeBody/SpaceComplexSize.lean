module

public import ThreeBody.SpaceComplexForm

/-! # Split a complex state into two real ones and control its size -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma sample_decode (z : ComplexState) (i : Coord) :
    sample (decode z) i = (z i).re := by
  rw [decode_apply]
  rcases i with ⟨i,j,k⟩ | i
  · fin_cases i <;> fin_cases j <;> simp [sample,take,assemble,read3,read4]
  fin_cases i <;> simp [sample,assemble]

lemma read4_norm (z : ComplexState) (i : Fin 2) (j : Fin 3) :
    ‖read4 z i j‖ ≤ 2 * ‖z‖ := by
  have h (k : Fin 4) : (read4 z i j k)^2 ≤ ‖z‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
      (norm_le_pi_norm z (Sum.inl (i,j,k)))) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm4]
  linarith only [h 0,h 1,h 2,h 3]

lemma decode_norm (z : ComplexState) : ‖decode z‖ ≤ 2 * ‖z‖ := by
  have h (i : Fin 2) : ‖(z (Sum.inr i)).re‖ ≤ 2 * ‖z‖ := by
    rw [Real.norm_eq_abs]
    exact ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm z _)).trans
      (by linarith [norm_nonneg z])
  simp only [decode_apply,assemble,read3,Prod.norm_def,max_le_iff]
  exact ⟨⟨⟨read4_norm z 0 0,read4_norm z 0 1,read4_norm z 0 2⟩,
    read4_norm z 1 0,read4_norm z 1 1,read4_norm z 1 2⟩,h 0,h 1⟩

def imagState (z : ComplexState) : Sphere := decode (-Complex.I • z)

lemma sample_imagState (z : ComplexState) (i : Coord) :
    sample (imagState z) i = (z i).im := by
  rw [imagState,sample_decode,Pi.smul_apply,smul_eq_mul]
  simp [Complex.mul_re]

lemma complex_split (z : ComplexState) :
    encode (decode z) + Complex.I • encode (imagState z) = z := by
  funext i
  simp only [Pi.add_apply,encode_apply,sample_decode,Pi.smul_apply,smul_eq_mul,
    sample_imagState,mul_comm Complex.I]
  exact Complex.re_add_im _

lemma imag_encode (v : Sphere) : imagState (encode v) = 0 := by
  apply encode_injective
  funext i
  rw [encode_apply,sample_imagState,encode_apply,map_zero]
  simp

def splitSize (z : ComplexState) := ‖decode z‖ + ‖imagState z‖

lemma splitSize_nonneg (z : ComplexState) : 0 ≤ splitSize z :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma splitSize_le (z : ComplexState) : splitSize z ≤ 4 * ‖z‖ := by
  have h := decode_norm (-Complex.I • z)
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul] at h
  unfold splitSize imagState
  linarith only [h,decode_norm z]

lemma splitSize_real (v : Sphere) : splitSize (encode v) = ‖v‖ := by
  rw [splitSize,decode_encode,imag_encode,norm_zero,add_zero]

lemma splitSize_add (z w : ComplexState) :
    splitSize (z+w) ≤ splitSize z + splitSize w := by
  simp only [splitSize,imagState,smul_add,map_add]
  linarith only [norm_add_le (decode z) (decode w),
    norm_add_le (decode (-Complex.I • z)) (decode (-Complex.I • w))]

end ThreeBody.Space
