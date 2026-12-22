import RadialCheckSame

/-! Zero transverse height also admits a primitive with a nonzero cubic coefficient. -/
namespace Three.RadialCheck
noncomputable section
open Filter Topology Polynomial SampleSwap RadialRay
variable {s : ℝ}

def axial (s : ℝ) := (-1:ℝ)/(4*(s+1)^2*s^2)

lemma axial_rate (p : 0<s) :
    HasDerivAt axial (expression 1 0 (-2) 1 0 (fun t=>t+1) 0 s) s := by
  have a := hasDerivAt_id' s
  have t : 0<s+1 := by linarith
  have e := (hasDerivAt_const s (-1:ℝ)).div
    ((((a.add_const 1).pow 2).const_mul 4).mul (a.pow 2)) (by dsimp;positivity)
  convert e using 1
  · rfl
  simp only [expression,RadialForm.body,map_zero,add_zero,zero_add,zero_div]
  norm_num
  have u : 0<s+1+(s+1):=add_pos t t
  field_simp
  ring

def axialPoly : Polynomial (Polynomial ℝ) := 4*X*(C X+1)^2*C X^2+1

lemma eval_axial (s y : ℝ) :
    read (SampleLimit.atClock s) y axialPoly=4*y*(s+1)^2*s^2+1 := by
  simp [axialPoly,SampleLimit.atClock,map_ofNat]

theorem radial : OpenTest.primitive (expression 1 0 (-2) 1 0 (fun t=>t+1) 0) := by
  refine ⟨axial,?_,axialPoly,?_,?_⟩
  · exact (eventually_gt_atTop 0).mono fun _ h=>axial_rate h
  · intro e
    have h:=eval_axial 0 0
    rw [e,map_zero] at h
    norm_num at h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  rw [eval_axial,axial]
  have t : 0<s+1 := by linarith
  field_simp
  ring
end
end Three.RadialCheck
