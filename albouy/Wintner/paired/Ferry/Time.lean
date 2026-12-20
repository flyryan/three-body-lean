module

public import Ferry.Optics

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def half (r : ℝ→ℝ) (t:ℝ) := √(r t)/t
def momentum (z w : ℝ→V ℝ) (t:ℝ) := z t ⨯₃ w t
def impulse (z w : ℝ→V ℝ) (c t:ℝ) := zoom t • (c • swing z w (radius z) t)

lemma uniform (w : ℝ→V ℝ) (a : 0<radius z t) :
    momentum z w t=√(radius z t) • swing z w (radius z) t := by
  simp only [momentum,swing,ray,drift,map_smul,LinearMap.smul_apply,smul_smul]
  rw [←mul_assoc,←sq,Real.sq_sqrt a.le,mul_inv_cancel₀ a.ne',one_smul]

lemma multiply (p : Duo c z w g f) :
    Tendsto (fun t=>half (radius z) t*Real.log t) atTop (𝓝 0) := by
  have k:= Horizon.beats Polynomial.X (by norm_num:0<(1:ℝ)/2)
  simp only [Polynomial.eval_X,←Real.sqrt_eq_rpow] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t h
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith)) (Real.log_nonneg h)
  filter_upwards [p.unit,eventually_ge_atTop (1:ℝ)] with t a h
  have d : 0<t:=by linarith
  calc
    _ ≤ √t/t*Real.log t := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt a) d.le) (Real.log_nonneg h)
    _ = _ := by field_simp; rw [Real.sq_sqrt d.le]

lemma vanish {l : Filter ℝ} (p : Duo c z w g f) (b : l ≤ atTop)
    (d : Tendsto (impulse z w c) l (𝓝 X)) : Tendsto (momentum z w) l (𝓝 0) := by
  have h:= ((multiply p).mono_left b).smul ((tendsto_const_nhds (x:=c⁻¹)).smul d)
  rw [zero_smul] at h
  refine h.congr' ?_
  filter_upwards [p.pos.filter_mono b,(eventually_gt_atTop (1:ℝ)).filter_mono b] with t a j
  have k:=Real.log_pos j
  have m:0<t:=by linarith
  rw [impulse,uniform w a,half,zoom,smul_comm c⁻¹,inv_smul_smul₀ p.mass.ne',smul_smul]
  congr 1
  field_simp

end Ferry
