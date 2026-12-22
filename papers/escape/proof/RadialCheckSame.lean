import RadialRayFinal

/-! Equal center shifts admit an algebraic primitive with a nonzero cubic coefficient. -/
namespace Three.RadialCheck
noncomputable section
open Filter Topology Polynomial SampleSwap RadialRay
variable {s : ℝ}

def radius (s : ℝ) := Real.sqrt (s^2+1)
def common (s : ℝ) := -(radius s/((radius s+s)^2*s^2))

lemma positive (s : ℝ) : 0 < radius s := Real.sqrt_pos.mpr (by positivity)
lemma square (s : ℝ) : radius s^2=s^2+1 := Real.sq_sqrt (by positivity)

lemma slope (s : ℝ) : HasDerivAt radius (s/radius s) s := by
  have d := (((hasDerivAt_id' s).pow 2).add_const 1).sqrt (by simp only [Pi.pow_apply]; positivity)
  convert d using 1
  · rfl
  norm_num [radius, Pi.pow_apply]
  ring

lemma derivative (p : 0<s) :
    HasDerivAt common (expression 0 0 (-1) 2 0 radius 0 s) s := by
  have h:=(positive s).ne'
  have t:=(add_pos (positive s) p).ne'
  have a := slope s
  have d := hasDerivAt_id' s
  have e := (a.div (((a.add d).pow 2).mul (d.pow 2))
    (mul_ne_zero (pow_ne_zero 2 t) (pow_ne_zero 2 p.ne'))).neg
  convert e using 1
  · rfl
  simp only [expression,RadialForm.body,map_zero,add_zero,zero_add,zero_div]
  norm_num
  field_simp
  ring

def equalPoly : Polynomial (Polynomial ℝ) :=
  (X*C X^2-2*C X*((C X)^2+1))^2-((C X)^2+1)*(2*C X^2+1)^2

lemma eval_equal (s y : ℝ) :
    read (SampleLimit.atClock s) y equalPoly =
    (y*s^2-2*s*(s^2+1))^2-(s^2+1)*(2*s^2+1)^2 := by
  simp [equalPoly,SampleLimit.atClock, map_ofNat]

theorem coincident : OpenTest.primitive (expression 0 0 (-1) 2 0 radius 0) := by
  refine ⟨common,?_,equalPoly,?_,?_⟩
  · exact (eventually_gt_atTop 0).mono fun _ h=>derivative h
  · intro e
    have h:=eval_equal 0 0
    rw [e,map_zero] at h
    norm_num at h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  rw [eval_equal]
  have l : common s*s^2-2*s*(s^2+1)= -radius s*(2*s^2+1) := by
    rw [common]
    have t:=(add_pos (positive s) h).ne'
    field_simp
    ring_nf
    grind [square]
  rw [l,mul_pow,neg_sq,square,sub_self]
end
end Three.RadialCheck
