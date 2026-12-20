import ScaleScalarUniversal
import LargeLaunchFinal

/-! Both experimental geometries after an arbitrarily small explicit change of speed. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}

open ImpulseSpan

theorem band_coords {u : ℝ} (a : u ∈ A) : ∀ i, points u i ∈ A := by
  have g : (6:ℝ) ∈ A := by simp
  have k : (3:ℝ) ∈ A := by simp
  have y : (4:ℝ) ∈ A := by simp
  intro i
  rcases i with i|i <;> fin_cases i
  · exact g
  · exact zero_mem A
  · exact zero_mem A
  · exact sub_mem (mul_mem k a) g
  · exact mul_mem y a
  · exact zero_mem A

theorem band {u : ℝ} (a : u ∈ A) (r : 6/7 ≤ u)
    (h : 0 < x) (d : Transcendental ℚ x) :
    Universal (points u) (x • speeds) :=
  universal (band_coords a) (rational_coords (LargeLaunch.rational_band 1).2)
    (fun m => ImpulseSpan.eligible m r) h d

theorem both (h : 0 < x) (d : Transcendental ℚ x) :
    Universal (points 1) (x • speeds) ∧ Universal (points 2) (x • speeds) := by
  have c : (2:ℝ) ∈ A := by simp
  exact ⟨band (one_mem A) (by norm_num) h d,band c (by norm_num) h d⟩

theorem adjacent {ε : ℝ} (a : ε ∈ A) (b : 0 < ε) :
    let s := 1 + ε * factor
    1 < s ∧ s < 1 + ε ∧ Universal (points 1) (s • speeds) ∧
      Universal (points 2) (s • speeds) := by
  obtain ⟨i,j,k⟩ := near_one a b
  exact ⟨i,j,both (zero_lt_one.trans i) k⟩

end
end Three.ScaleScalar
