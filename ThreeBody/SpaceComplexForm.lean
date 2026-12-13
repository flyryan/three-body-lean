module

public import ThreeBody.SpaceAnalyticComplex

/-! # A multilinear holomorphic extension with independent arguments -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {d : ℕ}

def complexForm (A : Sphere [×d]→L[ℝ] Sphere) :
    ComplexState [×d]→L[ℂ] ComplexState :=
  ∑ j : Fin d → Coord,
    ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin d) ℂ).compContinuousLinearMap
      (fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) (j k))).smulRight
        (encode (A (fun i => basisEntry (j i))))

lemma complexForm_apply (A : Sphere [×d]→L[ℝ] Sphere) (z : Fin d → ComplexState) :
    complexForm A z =
      ∑ j : Fin d → Coord, (∏ k, z k (j k)) • encode (A (fun i => basisEntry (j i))) := by
  unfold complexForm
  rw [sum_apply]
  rfl

lemma complexForm_diag (A : Sphere [×d]→L[ℝ] Sphere) (z : ComplexState) :
    complexForm A (fun _ => z) = extendForm A z := complexForm_apply A _

lemma complexForm_real (A : Sphere [×d]→L[ℝ] Sphere) (v : Fin d → Sphere) :
    complexForm A (fun i => encode (v i)) = encode (A v) := by
  have he := A.map_sum (α := fun _ => Coord) (fun k i => sample (v k) i • basisEntry i)
  simp only [reassemble] at he
  rw [complexForm_apply, he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.map_smul_univ (fun k => sample (v k) (j k)) (fun k => basisEntry (j k)), map_smul]
  simp only [encode_apply, ← Complex.ofReal_prod, Complex.coe_smul]

lemma complexForm_smooth (A : Sphere [×d]→L[ℝ] Sphere) :
    ContDiff ℂ 1 (fun z => complexForm A (fun _ => z)) := by
  simp only [complexForm_diag]
  exact extendForm_smooth A

end ThreeBody.Space
