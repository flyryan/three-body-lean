module

public import ThreeBody.ReadingAllowances

/-! # The actual continuous inverse map for a retained set of readings -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {u v : ℕ} {d : Data} {D L : ℤ} {J : Selection} {w : Inverse}

def Covered (J : Selection) (u v : ℕ) :=
  ∀ j : Slot, j ∉ J → j.val=u ∨ j.val=v

def project (J : Selection) (j : Slot) : (J → ℝ) →L[ℝ] ℝ :=
  if h : j ∈ J then ContinuousLinearMap.proj ⟨j,h⟩ else 0

def operator (J : Selection) (w : Inverse) : (J → ℝ) →L[ℝ] State :=
  ContinuousLinearMap.pi fun i =>
    (divisor:ℝ)⁻¹ • ∑ j : Slot, val (weight w i) j • project J j

lemma operator_value (J : Selection) (w : Inverse) (Y : J → ℝ) (i : Fin 12) :
    operator J w Y i = (∑ j : Slot, val (weight w i) j * project J j Y) / divisor := by
  simp only [operator,ContinuousLinearMap.pi_apply,smul_apply,
    sum_apply,smul_eq_mul,div_eq_mul_inv]
  exact mul_comm _ _

lemma operator_restrict (hw : test d u v D L w = true) (hJ : Covered J u v)
    (y : Report) (i : Fin 12) :
    operator J w (restrict J y) i = applyRow (weight w i) y / divisor := by
  rw [operator_value,applyRow]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ J
  · simp [project,hj,restrict]
  have hv : val (weight w i) j = 0 := by
    have hr := test_row hw i
    unfold val
    rcases hJ j hj with h|h
    · rw [h,hr.2.1,Int.cast_zero]
    · rw [h,hr.2.2.1,Int.cast_zero]
  rw [hv,zero_mul,zero_mul]

lemma project_bound (J : Selection) (Y : J → ℝ) (j : Slot) :
    |project J j Y| ≤ ‖Y‖ := by
  by_cases h : j ∈ J
  · simpa [project,h,Real.norm_eq_abs] using norm_le_pi_norm Y (⟨j,h⟩ : J)
  simp [project,h]

lemma operator_norm (hw : test d u v D L w = true) (J : Selection) :
    ‖operator J w‖ ≤ (w.norm:ℝ)/divisor := by
  have hm := (test_size hw).2
  have hd := divisor_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h := test_row hw i
  have h' : (mass (weight w i):ℝ) ≤ w.norm := by exact_mod_cast h.2.2.2.1
  rw [mass_real h.1] at h'
  rw [Real.norm_eq_abs,operator_value,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (Seven.Cube.sum_bound _ _ (norm_nonneg Y) (project_bound J Y) h') hd.le

end ThreeBody.Recovery.Stored
