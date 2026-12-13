module

public import ThreeBody.PowerLoss
public import ThreeBody.PowerUniform

/-! # Endpoint speed, gap, and energy under uniform convergence -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
namespace Family

variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}
variable {s lam Tmax : ℝ} (A : Family L p s lam Tmax d)
include A

lemma upper_field : Tendsto (fun i => s + d i) L (𝓝 s) := by
  simpa only [add_zero] using A.tol.const_add s

lemma lower_field : Tendsto (fun i => s - d i) L (𝓝 s) := by
  simpa only [sub_zero] using A.tol.const_sub s

lemma thin_cube : Tendsto (fun i => (p i).ε^3) L (𝓝 0) := by
  simpa using A.thin.pow 3

lemma loss_zero : Tendsto (fun i => loss (p i).ε s lam Tmax (d i)) L (𝓝 0) := by
  have hu := A.thin_cube.mul_const
    ((2*(s+1)+1)*((3*lam+1)*Tmax) + rateCap s lam Tmax * Tmax)
  have hh := hu.div A.lower_field A.strength.ne'
  rw [zero_mul,zero_div] at hh
  exact hh

/-- The terminal condition gives this product before either factor is known. -/
lemma impulse : Tendsto (fun i => (p i).ε^3 * ((p i).u (p i).T * (p i).W (p i).T))
    L (𝓝 s) := by
  have he : Tendsto (fun i => (p i).ε^3 * rateCap s lam Tmax * Tmax) L (𝓝 0) := by
    simpa only [zero_mul] using (A.thin_cube.mul_const (rateCap s lam Tmax)).mul_const Tmax
  have hl := A.lower_field.sub he
  have hu := A.upper_field.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  exact hl.squeeze' hu (A.bounds.mono fun _ h => h.terminal.1)
    (A.bounds.mono fun _ h => h.terminal.2)

lemma scaled_W : Tendsto (fun i => (p i).ε^3 * (p i).W (p i).T) L (𝓝 0) := by
  have hu := A.thin_cube.mul_const ((3 * lam + 1) * Tmax)
  rw [zero_mul] at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [A.bounds] with i B
    exact mul_nonneg (pow_nonneg B.small.le _) (B.torque B.finish).1
  filter_upwards [A.bounds] with i B
  exact mul_le_mul_of_nonneg_left (B.torque B.finish).2 (pow_nonneg B.small.le _)

lemma speed_top : Tendsto (fun i => (p i).u (p i).T) L atTop := by
  apply tendsto_atTop.2
  intro b
  have hz := A.scaled_W.const_mul b
  rw [mul_zero] at hz
  filter_upwards [A.bounds,hz.eventually (gt_mem_nhds (half_pos A.strength)),
    A.impulse.eventually (lt_mem_nhds (half_lt_self A.strength))] with i B h₁ h₂
  have hw := mul_nonneg (pow_nonneg B.small.le 3) (B.torque B.finish).1
  apply le_of_lt
  apply lt_of_mul_lt_mul_right _ hw
  rw [mul_left_comm ((p i).u (p i).T)]
  exact lt_trans h₁ h₂

lemma end_zero : Tendsto (fun i => (p i).a (p i).T) L (𝓝 0) := by
  have hh := A.loss_zero.sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_const_nhds.squeeze' hh (A.bounds.mono fun i B => (B.gap _ B.finish).le) ?_
  filter_upwards [A.bounds] with i B
  have h := B.tilt_loss B.finish
  rw [B.focus,sub_zero,mul_one] at h
  exact Real.le_sqrt_of_sq_le h

lemma end_energy :
    Tendsto (fun i => (p i).a (p i).T * (p i).u (p i).T ^ 2) L (𝓝 (2*s)) := by
  have hz := A.end_zero.const_sub 1
  have hl := (A.lower_field.const_mul 2).mul hz
  have hu := (A.upper_field.const_mul 2).mul hz
  rw [sub_zero,mul_one] at hl hu
  exact hl.squeeze' hu (A.bounds.mono fun _ B => (B.energy B.finish).1)
    (A.bounds.mono fun _ B => (B.energy B.finish).2)

end Family
end ThreeBody.Release.Power
