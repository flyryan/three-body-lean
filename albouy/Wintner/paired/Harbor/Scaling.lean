module

public import Harbor.Speed

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable (p : Duo c z w g f)
include p

lemma Duo.step_bound : capped (step (radius z)) := by
  have v : ∀ᶠ t in atTop, 3/2*(√(radius z t)*radial z w t) ≤ 9/2*(2*c+2) := by
    filter_upwards [p.damping,p.pos] with t h k
    have a:=mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (radial_bound z w k))
      (Real.sqrt_nonneg (radius z t))
    linarith
  obtain ⟨C,y⟩:=integrate_high p.height_rate v
  refine ⟨9/2*(2*c+2)+1,?_⟩
  filter_upwards [y,p.pos,(fall C).eventually (ge_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with t k h u b
  rw [step,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ b]
  linarith [(div_le_iff₀ b).mp u]

lemma Duo.tide_small :
    Tendsto (fun t=> radius z t^2 • f t) atTop (𝓝 0) := by
  obtain ⟨K,k,h⟩:=p.tide
  have e:=(p.little.pow 3).const_mul K
  rw [zero_pow (by decide:3≠0),mul_zero] at e
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ e
  filter_upwards [h,p.pos] with t a b
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
  exact le_of_eq (by rw [div_pow];ring)

lemma Duo.rescale :
    Tendsto (fun t=>radius z t^2 • g t - (-c) • ray z (radius z) t) atTop (𝓝 0) := by
  refine p.tide_small.congr' ?_
  filter_upwards [p.pos,p.gravity] with t a e
  rw [e,smul_add,smul_smul,ray,smul_smul,
    show radius z t^2*(-c / radius z t^3)= -c*(radius z t)⁻¹ by field_simp]
  abel

end Harbor
