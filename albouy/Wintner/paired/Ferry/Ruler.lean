module

public import Ferry.Case

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def ratio (z w : ℝ→V ℝ) (t:ℝ) := t*radial z w t/radius z t
def velocity (z w : ℝ→V ℝ) (t:ℝ) := √(radius z t) * radial z w t
def rate (z w : ℝ→V ℝ) (t:ℝ) := half (radius z) t/t * (ratio z w t/2-1)

variable (p : Duo c z w g f) (s : Parabolic c z w)

include s in
lemma growth : Tendsto (velocity z w) atTop (𝓝 (√(2*c))) := by
  have e:=(s.escapes.eventually (eventually_gt_atTop (0:ℝ)))
  refine s.velocity.sqrt.congr' ?_
  filter_upwards [s.increasing,e] with t a h
  rw [velocity,Real.sqrt_mul h.le,Real.sqrt_sq a.le]

include p s in
lemma ratio_limit : Tendsto (ratio z w) atTop (𝓝 (2/3)) := by
  have h:= (growth s).div (scale_step p s) (lead_pos p.mass).ne'
  rw [show √(2*c)/(3/2*√(2*c))=2/3 by have e:=p.mass;field_simp] at h
  refine h.congr' ?_
  filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t a k
  change velocity z w t / step (radius z) t = _
  rw [velocity,step,ratio]
  field_simp

include p s in
lemma half_zero : Tendsto (half (radius z)) atTop (𝓝 0) := by
  refine ((scale_step p s).div_atTop s.escapes).congr' ?_
  filter_upwards [p.pos] with t a
  rw [step,half]
  field_simp

include p in
lemma derivative_half :
    ∀ᶠ t in atTop,HasDerivAt (half (radius z)) (rate z w t) t := by
  filter_upwards [p.rad,p.pos,eventually_gt_atTop (0:ℝ)] with t h a k
  convert (h.sqrt a.ne').div (hasDerivAt_id' t) k.ne' using 1
  · rfl
  rw [rate,half,ratio]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt a.le]
  ring

include p in
lemma derivative_spin : ∀ᶠ t in atTop, HasDerivAt (momentum z w) (z t ⨯₃ f t) t := by
  filter_upwards [p.law,p.gravity] with t h a
  have d:=cross_deriv h.1 h.2
  rw [a,cross_self,zero_add,map_add,map_smul,cross_self,smul_zero,zero_add] at d
  exact d

end Ferry
