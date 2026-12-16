module

public import ThreeBody.SpatialTripleLimitCircle

/-! # Changing the velocities by at most the size of the parameter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}

lemma coord :
    ‖here.1‖≤3 ∧ ‖here.2.1‖≤3 ∧ ‖here.2.2‖≤3 := by
  have h (v : E) (hh : ⟪v,v⟫=6) : ‖v‖≤3 := by
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh]
  refine ⟨h _ ?_,h _ ?_,h _ ?_⟩
  all_goals
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [here,Real.inner_apply]

lemma bounded : ‖here‖≤3 ∧ ‖mirror‖≤3 := by
  simp only [Prod.norm_def,mirror, max_le_iff]
  exact ⟨coord,coord.1,coord.2.2,coord.2.1⟩

lemma distance (hx : |x|≤1/2) : ‖shot x-shot 0‖≤|x| := by
  have hp : 0<1+(x/16)^2 := by positivity
  have ha : |1-α x|≤|x|/8 := by
    rw [show 1-α x=2*(x/16)^2/(1+(x/16)^2) by unfold α;field_simp;ring,
      abs_of_nonneg (by positivity),div_le_iff₀ hp]
    nlinarith only [sq_abs x,mul_le_mul_of_nonneg_left hx (abs_nonneg x),
      mul_nonneg (abs_nonneg x) (sq_nonneg x),abs_nonneg x]
  have hb : |β x|≤|x|/8 := by
    rw [β,abs_div,abs_mul,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    norm_num
    linarith only [mul_nonneg (abs_nonneg x) (sq_nonneg x)]
  rw [radial,shot,speed,speed,
    show (-α x) • here + β x • mirror - ((-(1:ℝ)) • here + (0:ℝ) • mirror) =
      (1-α x) • here+β x • mirror by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ := mul_le_mul ha bounded.1 (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul hb bounded.2 (norm_nonneg _) (by positivity)
  linarith only [h₁,h₂,abs_nonneg x]

end TripleLimit
end ThreeBody.Space
