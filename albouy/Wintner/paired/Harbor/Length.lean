module

public import Harbor.Binary

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
lemma len_ge (X : V ℝ) : 0 ≤ len X := by
  rw [len,root_real]
  exact Real.sqrt_nonneg _

lemma le_len (X : V ℝ) : ‖X‖ ≤ len X := by
  apply (pi_norm_le_iff_of_nonneg (len_ge X)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (len_ge X)
  rw [sq_abs,len_sq,Matrix.vec3_dotProduct]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (X 0),sq_nonneg (X 1),sq_nonneg (X 2)]

lemma len_upper (X : V ℝ) : len X ≤ 3*‖X‖ := by
  have h (i : Idx) := sq_le_sq' (abs_le.mp (show |X i|≤‖X‖ from norm_le_pi_norm X i)).1
    (abs_le.mp (show |X i|≤‖X‖ from norm_le_pi_norm X i)).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq,Matrix.vec3_dotProduct]
  nlinarith [h 0,h 1,h 2]

lemma dot_bound (X Y : V ℝ) : |X ⬝ᵥ Y| ≤ 3 * len X * ‖Y‖ := by
  have h (i : Idx) : |X i * Y i| ≤len X * ‖Y‖ := by
    rw [abs_mul]
    exact mul_le_mul ((norm_le_pi_norm X i).trans (le_len X)) (norm_le_pi_norm Y i)
      (abs_nonneg _) (len_ge _)
  rw [Matrix.vec3_dotProduct]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (h 2)).trans (by
    linarith [h 0,h 1]))

lemma len_limit (h : Tendsto x atTop (𝓝 X)) :
    Tendsto (fun t=>len (x t)) atTop (𝓝 (len X)) := by
  simp_rw [len,root_real]
  exact (limit_dot h h).sqrt

end Harbor
