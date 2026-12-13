module

public import ThreeBody.SpaceJetField
public import ThreeBody.SpaceInterpolation

/-! # The nth coefficient of the polynomial field uses only real evaluations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial Metric

def prefixValue (u : ℕ → Sphere) (n j : ℕ) : Sphere :=
  ∑ k ∈ Finset.range (n+1), (j:ℝ)^k • u k

/-- Finite real arithmetic. This representation uses no complex multilinear
witnesses, no derivatives of a solution and no unknown sample of its path. -/
def sampleField (M : Masses) (e : ℝ) (u : ℕ → Sphere) (n : ℕ) : Sphere :=
  ∑ j ∈ nodes n, (sampleWeight n j:ℝ) • sphereField M e (prefixValue u n j)

lemma sampleField_congr {u w : ℕ → Sphere} {n : ℕ} (M : Masses) (e : ℝ)
    (h : ∀ k ≤ n, u k = w k) : sampleField M e u n = sampleField M e w n := by
  have he (j : ℕ) : prefixValue u n j = prefixValue w n j :=
    Finset.sum_congr rfl fun k hk =>
      congrArg ((j:ℝ)^k • ·) (h k (Finset.mem_range_succ_iff.mp hk))
  simp only [sampleField,he]

lemma sampleField_zero (M : Masses) (e : ℝ) (u : ℕ → Sphere) :
    sampleField M e u 0 = sphereField M e (u 0) := by
  simp [sampleField,nodes,prefixValue,sampleWeight,Lagrange.basis]

def entryPoly (u : ℕ → Sphere) (n : ℕ) (i : Coord) : ℂ[X] :=
  prefixPoly (fun k => encode (u k) i) n

lemma entryPoly_degree (u : ℕ → Sphere) (n : ℕ) (i : Coord) :
    (entryPoly u n i).natDegree ≤ n := prefixPoly_degree _ _

lemma entryPoly_eval (u : ℕ → Sphere) (n j : ℕ) :
    (fun i => (entryPoly u n i).eval (j:ℂ)) = encode (prefixValue u n j) := by
  funext i
  simp only [entryPoly,prefixPoly_eval,prefixValue,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_natCast]

variable {M : Masses} {e : ℝ} {A : Sphere [×8]→L[ℝ] Sphere}
  {B : Sphere [×10]→L[ℝ] Sphere} {F : ℂ → ComplexState} {u : ℕ → Sphere} {n : ℕ}

lemma polyField_coeff (hr : ∀ v : Sphere,
    complexField A B (encode v) = encode (sphereField M e v))
    (u : ℕ → Sphere) (n : ℕ) (i : Coord) :
    (polyField A B (entryPoly u n) i).coeff n = encode (sampleField M e u n) i := by
  rw [field_sample_formula _ (polyField_degree A B (entryPoly_degree u n) i)]
  simp only [polyField_eval,entryPoly_eval,hr,sampleField,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_ratCast]

lemma entryPoly_fits (hf : DifferentiableOn ℂ F (ball 0 1))
    (hu : ∀ k ≤ n, encode (u k) = discCoeff F k) (i : Coord) :
    Fits n (fun z => F z i) (entryPoly u n i) := by
  apply Fits.prefix ((discCoord_diff hf i).analyticAt (ball_mem_nhds _ zero_lt_one))
  intro m hm
  rw [discCoeff_apply hf,hu m hm]

theorem sampleField_coefficient (hr : ∀ v : Sphere,
    complexField A B (encode v) = encode (sphereField M e v))
    (hf : DifferentiableOn ℂ F (ball 0 1))
    (hu : ∀ k ≤ n, encode (u k) = discCoeff F k) (i : Coord) :
    discCoeff (fun z => complexField A B (F z) i) n = encode (sampleField M e u n) i :=
  ((polyField_fits A B (entryPoly_fits hf hu) i).matchCoeff n le_rfl).trans
    (polyField_coeff hr u n i)

end ThreeBody.Space
