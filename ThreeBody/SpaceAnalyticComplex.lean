module

public import ThreeBody.SpaceAnalyticCoord

/-! # Complexification of the two multilinear terms without conjugation -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

def basisEntry (i : Coord) : Sphere := decode (Pi.single i 1)

lemma encode_expansion (v : Sphere) :
    ∑ i : Coord, sample v i • (Pi.single i (1:ℂ) : ComplexState) = encode v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, Complex.real_smul, encode_apply]

lemma reassemble (v : Sphere) : ∑ i : Coord, sample v i • basisEntry i = v := by
  simpa only [basisEntry, map_sum, map_smul, decode_encode] using
    congrArg decode (encode_expansion v)

variable {d : ℕ}

def extendForm (A : Sphere [×d]→L[ℝ] Sphere) (z : ComplexState) : ComplexState :=
  ∑ j : Fin d → Coord, (∏ k, z (j k)) • encode (A (fun i => basisEntry (j i)))

lemma extendForm_smooth (A : Sphere [×d]→L[ℝ] Sphere) :
    ContDiff ℂ 1 (extendForm A) := by
  unfold extendForm
  apply ContDiff.sum
  intro j _
  have h : ContDiff ℂ 1 (fun z : ComplexState => ∏ k, z (j k)) := by
    apply contDiff_prod (f := fun k (z : ComplexState) => z (j k))
    intro k _
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) (j k)).contDiff
  exact h.smul contDiff_const

lemma extendForm_real (A : Sphere [×d]→L[ℝ] Sphere) (v : Sphere) :
    extendForm A (encode v) = encode (A (fun _ => v)) := by
  have he := A.map_sum (α := fun _ => Coord) (fun _ i => sample v i • basisEntry i)
  simp only [reassemble] at he
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.map_smul_univ (fun k => sample v (j k)) (fun k => basisEntry (j k)), map_smul]
  simp only [encode_apply, ← Complex.ofReal_prod, Complex.coe_smul]

theorem sphere_complex (M : Masses) (e : ℝ) :
    ∃ G : ComplexState → ComplexState, ContDiff ℂ 1 G ∧
      ∀ v : Sphere, G (encode v) = encode (sphereField M e v) := by
  obtain ⟨A,B,h⟩ := sphere_decomposition M e
  refine ⟨fun z => extendForm A z + extendForm B z,
    (extendForm_smooth A).add (extendForm_smooth B), ?_⟩
  intro v
  simp only [extendForm_real, h, map_add]

end ThreeBody.Space
