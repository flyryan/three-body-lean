module

public import Harbor.Flatten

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

lemma Duo.cost :
    Tendsto (fun t=>t^2*(2*(w t ⬝ᵥ f t))) atTop (𝓝 0) := by
  obtain ⟨K,k,T⟩:=p.tide
  have m:=p.speed_limit.const_mul (6*K)
  rw [mul_zero] at m
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) ?_ m
  filter_upwards [T,eventually_gt_atTop (0:ℝ)] with t a b
  rw [Function.comp_apply,abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos b),abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((dot_bound _ _).trans (mul_le_mul_of_nonneg_left a (mul_nonneg (by norm_num)
      (len_ge (w t))))) (by norm_num : (0:ℝ)≤2)) (sq_nonneg t))
  exact le_of_eq (by field_simp;ring)

lemma Duo.error :
    Tendsto (fun t=>z t ⬝ᵥ f t) atTop (𝓝 0) := by
  obtain ⟨K,k,T⟩:=p.tide
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) ?_ (fall (3*K))
  filter_upwards [p.positive,T] with t h a
  obtain ⟨s,b,g⟩:=h
  have tp:0<t:=by linarith
  apply (dot_bound _ _).trans
  change 3*radius z t*‖f t‖≤_
  apply (mul_le_mul_of_nonneg_left a (by positivity:0 ≤3*radius z t)).trans
  exact (show 3*radius z t*(K*radius z t/t^3)≤3*t*(K*t/t^3) by gcongr).trans
    (le_of_eq (by field_simp))

lemma Duo.energy_limit :
    ∃ e, Tendsto (energy w (radius z) c) atTop (𝓝 e) ∧
      Tendsto (fun t=> t*(energy w (radius z) c t-e)) atTop (𝓝 0) := by
  have h : ∀ᶠ t in atTop,HasDerivAt (energy w (radius z) c)
      (t^2*(2*(w t ⬝ᵥ f t))/t/t) t := by
    filter_upwards [p.work,eventually_gt_atTop (0:ℝ)] with t a b
    convert a using 1
    field_simp
  simpa only [neg_zero] using Horizon.first_tail h p.cost

end Harbor
