module

public import Harbor.Increase

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable (p : Duo c z w g f) (s : Tendsto (swing z w (radius z)) atTop (𝓝 0))
include p s

lemma Duo.equilibrium :
    Tendsto (fun t=>t*energy w (radius z) c t) atTop (𝓝 0) := by
  obtain ⟨e,a,b⟩:=p.energy_limit
  have h:=a.add ((fall (2*c)).comp (p.escape s))
  rw [add_zero] at h
  have e₀ : e=0 := by
    refine le_antisymm (p.nonpos a) (ge_of_tendsto h ?_)
    refine Eventually.of_forall fun t=>?_
    simp only [energy,Function.comp_apply,sub_add_cancel]
    exact dot_nonneg _
  simpa only [e₀,sub_zero] using b

lemma Duo.rate_limit :
    Tendsto (fun t=>radius z t * radial z w t^2) atTop (𝓝 (2*c)) := by
  have h := ((p.little.mul (p.equilibrium s)).add_const (2*c)).sub (limit_dot s s)
  rw [zero_mul,zero_add,zero_dotProduct,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t d a
  change radius z t/t*(t*energy w (radius z) c t)+2*c-turn z w t=_
  rw [energy,turn_eq w d]
  field_simp
  ring

lemma Duo.height_limit : Tendsto (step (radius z)) atTop (𝓝 (3/2*√(2*c))) := by
  refine ramp_limit p.height_rate ?_
  refine ((p.rate_limit s).sqrt.const_mul (3/2)).congr' ?_
  filter_upwards [p.pos,p.rising s] with t d a
  rw [Real.sqrt_mul d.le,Real.sqrt_sq a.le]

lemma Duo.law_limit :
    Tendsto (fun t=>radius z t^3 / t^2) atTop (𝓝 (9*c/2)) := by
  have h := (p.height_limit s).pow 2
  rw [mul_pow, Real.sq_sqrt (mul_pos (by norm_num) p.mass).le,
    show ((3:ℝ)/2)^2*(2*c) = 9*c/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [p.pos] with t a
  rw [step,div_pow,mul_pow,Real.sq_sqrt a.le,pow_succ _ 2]

end Harbor
