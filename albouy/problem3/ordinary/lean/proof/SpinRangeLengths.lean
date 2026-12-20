import SpinRangeSequence

/-! Each of the three distances belongs to every real subfield. -/
namespace Three.SpinRange
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField SpinEnergy ImpulseSpan Filter Topology
variable {m : Data} {K : Subfield ℝ} {d h w x u : ℝ} {k : ℕ}


theorem sideY (k : ℕ) :
    RealPhase.dist (points (offset k)) .y = 6+slope k*offset k := by
  have v := slope_pos k
  have w := large k
  have f : 0 < offset k := zero_lt_one.trans_le w
  rw [RealPhase.dist,qy,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by positivity)]
  norm_num [dot3]
  nlinarith only [conic k]

theorem sideZ (k : ℕ) :
    RealPhase.dist (points (offset k)) .z = 5*offset k := by
  have f : 0 < offset k := zero_lt_one.trans_le (large k)
  rw [RealPhase.dist,qz,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by positivity)]
  norm_num [dot3]
  ring

theorem in_field (K : Subfield ℝ) (k : ℕ) : offset k ∈ K ∧ slope k ∈ K := by
  have a : base k ∈ K := add_mem (by simp) (one_mem K)
  exact ⟨div_mem (mul_mem (mul_mem (by simp) a)
    (sub_mem (mul_mem (by simp) a) (one_mem K))) (sub_mem (mul_mem (by simp) a) (one_mem K)),
    sub_mem (by simp) (div_mem (one_mem K) a)⟩

theorem geometry (K : Subfield ℝ) (k : ℕ) :
    ScaleScalar.Geometry K (points (offset k)) speeds := by
  obtain ⟨a,b⟩ := in_field K k
  constructor
  · intro i
    rcases i with i|i <;> fin_cases i
    · change (6:ℝ) ∈ K; simp
    · exact zero_mem K
    · exact zero_mem K
    · exact sub_mem (mul_mem (show (3:ℝ) ∈ K by simp) a) (show (6:ℝ) ∈ K by simp)
    · exact mul_mem (show (4:ℝ) ∈ K by simp) a
    · exact zero_mem K
  · have y : FreeRank.RationalPoint speeds := (LargeLaunch.rational_band 1).2
    obtain ⟨f,g⟩ := y
    intro i
    rw [←g i]
    rw [Rat.cast_def]
    exact div_mem (by simp) (by simp)
  intro i
  cases i
  · rw [ScaleScalar.side];simp
  · rw [sideY]; exact add_mem (show (6:ℝ) ∈ K by simp) (mul_mem b a)
  · rw [sideZ]; exact mul_mem (show (5:ℝ) ∈ K by simp) a

end
end Three.SpinRange
