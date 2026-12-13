module

public import ThreeBody.ObliqueVirial

/-! # The duration of a noncollinear close-pair drop -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Site
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {z r h : ℝ}
variable (B : Site L p x s lam K Tmax c d z r h)
include B

lemma scale_eq (hz : z ≠ 0) : scale s c d r h = 1 := by
  have := B.strength
  unfold scale
  rw [B.projection_eq hz]
  field_simp
  ring

lemma time_rate :
    Tendsto (fun i => (p i).a (x i) * (rate (p i) s 0 (x i) - 1)) L (𝓝 0) := by
  have ht := B.radius_lim.mul ((B.rate_lim 0).sub_const 1)
  by_cases hz : z = 0
  · rwa [hz,zero_mul] at ht
  rwa [B.scale_eq hz,B.projection_eq hz,one_pow,pow_zero,mul_one,
    div_self B.strength.ne',sub_self,mul_zero] at ht

end Site
namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma elapsed_error : Tendsto (fun i =>
    Power.elapsed.clock s ((p i).u (p i).T) - (p i).T) L (𝓝 0) := by
  apply A.weighted_test (y := fun i t => Power.elapsed.clock s ((p i).u t) - t)
    (dy := fun i t => rate (p i) s 0 t - 1)
  · filter_upwards [A.near] with i N
    exact ⟨((Power.elapsed.clock_cont A.strength).comp_continuousOn N.ordinary.1).sub
      (continuousOn_id' _),fun t ht => (N.along Power.elapsed ht).sub (hasDerivAt_id' t),
      by simp [N.rest,Power.Kernel.clock_zero]⟩
  intro w hw
  apply A.by_site hw
  exact fun _ _ _ _ B => B.time_rate

/-- For any limiting interior direction, the first-alignment time approaches
the isolated close pair's fall time. -/
theorem time_limit : Tendsto (fun i => (p i).T) L (𝓝 (π / (2*√(2*s)))) := by
  have hh := (A.at_end Power.elapsed).sub A.elapsed_error
  simpa only [sub_zero,sub_sub_cancel,Power.time_value A.strength] using hh

lemma scaled_speed :
    Tendsto (fun i => (p i).ε^3 * (p i).u (p i).T) L
      (𝓝 (s * d / (3*lam*c*d * √(2/s) * (5*π/32)))) := by
  have := A.strength
  have := A.grav
  have := A.angle.1
  have := A.sine
  have hp : 0 < 3*lam*c*d * √(2/s) * (5*π/32) := by positivity
  apply (A.tangent_end.div A.impulse_limit hp.ne').congr'
  filter_upwards [A.near,A.impulse_limit.eventually (lt_mem_nhds hp)] with i N hu
  have he := N.small
  have hh := (div_pos_iff_of_pos_right (pow_pos he 3)).mp hu
  simp only [Pi.div_apply]
  field_simp

end Family

end ThreeBody.Release.Oblique
