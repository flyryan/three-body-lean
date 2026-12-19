module

public import Outbound.Orbit

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

lemma small_integral (p : Continuous h) (n : h 0=0) :
    Tendsto (fun t => t • integ (work h) (clock t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,d,f⟩ := Metric.continuousAt_iff.mp (p.continuousAt (x:=0)) (ε/4) (by positivity)
  filter_upwards [clock_small d] with t q
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos q.1]
  have w (s : ℝ) (m : s∈Icc 0 (clock t)) : ‖h s‖≤ε/4 := by
    simpa only [n,dist_zero_right] using
      (f (x:=s) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg m.1];exact m.2.trans_lt q.2.2)).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (work_bound q.2.1.le w) q.1.le)
  rw [show t * (2*clock t * (ε/4) * clock t) = ε/2 by
    linear_combination ε/2 * clock_mul q.1]
  linarith

lemma offset_eq (F : E → E) (u b : E) (h : ℝ → E) (z : 0<t) :
    position F u b h t - t • u + Real.log t • F u = b + t • integ (work h) (clock t) := by
  have v : t * (clock t * (2*(clock t * Real.log (clock t)))) = -Real.log t := by
    rw [show t * (clock t * (2*(clock t * Real.log (clock t))))=
      (t * clock t^2) * (2 * Real.log (clock t)) by ring,clock_mul z,one_mul,clock_log z]
  simp only [position,scaled,floorTerm,smul_add,smul_smul,v,←pow_two,clock_mul z,one_smul]
  module

lemma Solution.offset (l : Solution F u b h a) :
    Tendsto (fun t=>position F u b h t - t • u + Real.log t • F u) atTop (𝓝 b) := by
  have w := (small_integral l.path.1 l.zero).const_add b
  rw [add_zero] at w
  exact w.congr' ((eventually_gt_atTop 0).mono fun _ z => (offset_eq _ _ _ _ z).symm)

end Outbound
