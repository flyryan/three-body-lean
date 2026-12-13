module

public import ThreeBody.SpatialChain

/-! # Euclidean deviation and the exact error of rational rescaling -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Steps
variable {M : Masses} {e s t u : ℝ} {z : ℝ → Phase} {v w : ℝ → Sphere}
  {A B : Sphere} {N j m p : ℕ} {angles : ℕ → ℝ} {Y : ℕ → Sphere}

/-- Euclidean length across all 26 coordinates. Product-norm errors
are converted at the initial state, rounding and truncation only. -/
def dev (A : Sphere) : ℝ := √(sq A)

lemma dev_nonneg (A : Sphere) : 0 ≤ dev A := Real.sqrt_nonneg _

lemma dev_sq (A : Sphere) : dev A ^ 2 = sq A := Real.sq_sqrt (length_nonneg _)

lemma block_dev (A : Sphere) : ‖A‖ ≤ dev A :=
  (Real.le_sqrt (norm_nonneg _) (length_nonneg _)).mpr (sq_lower A)

lemma dev_block (A : Sphere) : dev A ≤ 3 * ‖A‖ := by
  rw [dev,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [sq_upper A,sq_nonneg ‖A‖]⟩

lemma dev_zero (h : dev A = 0) : A = 0 :=
  norm_le_zero_iff.mp ((block_dev A).trans_eq h)

lemma dev_lower (A B : Sphere) : (dev A - dev B)^2 ≤ sq (A-B) := by
  rcases (dev_nonneg A).eq_or_lt with ha|ha
  · rw [← ha,dev_zero ha.symm,zero_sub,neg_sq,dev_sq,zero_sub]
    simpa only [neg_one_smul,neg_sq,one_pow,one_mul] using (sq_smul (-1) B).symm.le
  rcases (dev_nonneg B).eq_or_lt with hb|hb
  · rw [← hb,dev_zero hb.symm,sub_zero,sub_zero,dev_sq]
  have h := length_nonneg (A - (dev A / dev B) • B)
  rw [sq_line,← dev_sq A,← dev_sq B] at h
  field_simp at h
  rw [zero_mul] at h
  nlinarith only [nonneg_of_mul_nonneg_right h ha]

lemma dev_add (A B : Sphere) : dev (A+B) ≤ dev A + dev B := by
  have h := sq_line A B (-1)
  rw [neg_one_smul,sub_neg_eq_add] at h
  rw [dev,Real.sqrt_le_iff]
  refine ⟨add_nonneg (dev_nonneg _) (dev_nonneg _),?_⟩
  nlinarith only [dev_lower A B,h,dev_sq A,dev_sq B]

lemma dev_triangle (A B C : Sphere) : dev (A-C) ≤ dev (A-B) + dev (B-C) := by
  simpa only [sub_add_sub_cancel] using dev_add (A-B) (B-C)

/-- The shrink error in squared Euclidean distance is at most quadratic
in the original squared error. -/
lemma shrink_excess (h : sq A = 1) (B : Sphere) :
    sq (A - shrink B) ≤ sq (A-B) + (sq (A-B))^2/4 := by
  let c := 2/(1+sq B)
  have hc : c * (1+sq B) = 2 := by
    have hb := length_nonneg B
    exact div_mul_cancel₀ _ (by positivity)
  have he : sq (A - shrink B) = c * sq (A-B) - (1-c)^2 := by
    rw [shrink,sq_line,h]
    change c * sq (A-B) + (1-c)*(1-c*sq B) = _
    linear_combination (c-1) * hc
  rw [he]
  nlinarith only [sq_nonneg (1-c+sq (A-B)/2)]

lemma shrink_local (h : sq A = 1) (hd : dev (A-B) ≤ 1/16) :
    dev (A - shrink B) ≤ (2049/2048) * dev (A-B) := by
  have hd' : sq (A-B) ≤ 1/256 :=
    (dev_sq _).symm.trans_le ((pow_le_pow_left₀ (dev_nonneg _) hd 2).trans_eq (by norm_num))
  rw [dev,Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by norm_num) (dev_nonneg _),?_⟩
  rw [mul_pow,dev_sq]
  nlinarith only [shrink_excess h B,length_nonneg (A-B),
    mul_le_mul_of_nonneg_left hd' (length_nonneg (A-B))]

end Steps

end ThreeBody.Space
