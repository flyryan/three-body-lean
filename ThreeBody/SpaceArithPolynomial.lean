module

public import ThreeBody.SpaceArithTable

/-! # Recognizing field coefficients by polynomial identities at all integer nodes -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

open Polynomial

/-- The real prefix of one component of the normalized state. -/
noncomputable def realPrefix (u : ℕ → Sphere) (n : ℕ) (i : Coord) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1), C (sample (u k) i) * Polynomial.X^k

lemma realPrefix_coeff (u : ℕ → Sphere) (n : ℕ) (i : Coord)
    {m : ℕ} (hm : m ≤ n) : (realPrefix u n i).coeff m = sample (u m) i := by
  simp [realPrefix,Finset.mem_range_succ_iff.mpr hm]

lemma realPrefix_complex (u : ℕ → Sphere) (n : ℕ) (i : Coord) :
    (realPrefix u n i).map (algebraMap ℝ ℂ) = entryPoly u n i := by
  simp only [realPrefix,entryPoly,prefixPoly,encode_apply,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_pow,map_C,map_X,Complex.coe_algebraMap]

lemma realPrefix_eval (u : ℕ → Sphere) (n j : ℕ) (i : Coord) :
    (realPrefix u n i).eval (j:ℝ) = sample (prefixValue u n j) i := by
  apply Complex.ofReal_injective
  have eq := congrFun (entryPoly_eval u n j) i
  rw [← realPrefix_complex] at eq
  have h := Polynomial.eval_map_apply (p := realPrefix u n i) (algebraMap ℝ ℂ) (j:ℝ)
  rw [map_natCast] at h
  exact h.symm.trans eq

/-- An implementation may use convolution, with no evaluation of
interpolation weights. Agreement on all inputs j is used only in the
proof, to identify the resulting polynomial with the specified field. -/
theorem coeff_from_values {M : Masses} {e : ℝ} {u : ℕ → Sphere} {n : ℕ} {i : Coord}
    {p : ℝ[X]} (h : ∀ j : ℕ, p.eval (j:ℝ) =
      sample (sphereField M e (prefixValue u n j)) i) :
    p.coeff n = sample (sampleField M e u n) i := by
  obtain ⟨A,B,hAB⟩ := sphere_decomposition M e
  have he : p.map (algebraMap ℝ ℂ) = polyField A B (entryPoly u n) i := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨j,rfl⟩
    rw [Set.mem_ofPred_eq,polyField_eval,entryPoly_eval,complexField_real hAB]
    have eq := Polynomial.eval_map_apply (p := p) (algebraMap ℝ ℂ) (j:ℝ)
    rw [map_natCast,h] at eq
    exact eq
  have hc := polyField_coeff (complexField_real hAB) u n i
  rw [← he,coeff_map] at hc
  exact Complex.ofReal_injective hc

end Arithmetic

end ThreeBody.Space
