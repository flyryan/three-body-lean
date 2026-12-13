module

public import ThreeBody.SpaceComplexSize

/-! # Dimension-free bounds by expanding each complex slot in two real parts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {d : ℕ} {K : ℝ} {A : Sphere [×d]→L[ℝ] Sphere}

def splitPart (z : ComplexState) (i : Fin 2) : Sphere :=
  if i = 0 then decode z else imagState z

def splitUnit (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

lemma splitUnit_norm (i : Fin 2) : ‖splitUnit i‖ = 1 := by
  fin_cases i <;> simp [splitUnit]

lemma splitParts_sum (z : ComplexState) :
    ∑ j : Fin 2, splitUnit j • encode (splitPart z j) = z := by
  simp [Fin.sum_univ_two, splitPart, splitUnit, complex_split]

lemma splitParts_norm (z : ComplexState) :
    ∑ j : Fin 2, ‖splitPart z j‖ = splitSize z := by
  simp [Fin.sum_univ_two,splitPart,splitSize]

lemma complexForm_norm (hA : ‖A‖ ≤ K) (z : Fin d → ComplexState) :
    ‖complexForm A z‖ ≤ K * ∏ i, splitSize (z i) := by
  have he := (complexForm A).map_sum (α := fun _ => Fin 2)
    (fun i j => splitUnit j • encode (splitPart (z i) j))
  simp only [splitParts_sum] at he
  rw [he]
  simp_rw [← splitParts_norm]
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin 2)
    (fun i j => ‖splitPart (z i) j‖),Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [(complexForm A).map_smul_univ (fun i => splitUnit (j i))
    (fun i => encode (splitPart (z i) (j i))), complexForm_real A
      (fun i => splitPart (z i) (j i)), norm_smul, norm_prod]
  simp only [splitUnit_norm,Finset.prod_const_one,one_mul]
  exact (encode_norm _).trans (ContinuousMultilinearMap.le_of_opNorm_le hA _)

lemma complexForm_le (hA : ‖A‖ ≤ K) (z : Fin d → ComplexState)
    (b : Fin d → ℝ) (hb : ∀ i, splitSize (z i) ≤ b i) :
    ‖complexForm A z‖ ≤ K * ∏ i, b i := by
  refine (complexForm_norm hA z).trans (mul_le_mul_of_nonneg_left ?_
    ((norm_nonneg _).trans hA))
  exact Finset.prod_le_prod₀ (fun _ _ => splitSize_nonneg _) (fun i _ => hb i)

lemma complexForm_power (hA : ‖A‖ ≤ K) {z : ComplexState} {b : ℝ} (hz : splitSize z ≤ b) :
    ‖complexForm A (fun _ => z)‖ ≤ K * b^d := by
  simpa using complexForm_le hA (fun _ => z) (fun _ => b) (fun _ => hz)

end ThreeBody.Space
