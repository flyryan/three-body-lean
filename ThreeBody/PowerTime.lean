module

public import ThreeBody.PowerSample
public import ThreeBody.PowerLimit

/-! # Duration of the normalized fall -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
namespace Family

variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}
variable {s lam Tmax : ℝ} (A : Family L p s lam Tmax d)
include A

lemma at_end {n : ℕ} (K : Kernel n) :
    Tendsto (fun i => K.clock s ((p i).u (p i).T)) L (𝓝 (K.value s)) :=
  (K.clock_limit A.strength).comp A.speed_top

/-- The limiting time is the isolated two-body fall time at unit separation. -/
theorem time_limit :
    Tendsto (fun i => (p i).T) L (𝓝 (π / (2 * √(2*s)))) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T,
      elapsed.clock s ((p i).u (p i).T) = rate (p i) s 0 t * (p i).T :=
    A.bounds.mono fun _ B => elapsed.sampled B.strength B.toLaw
  obtain ⟨x,hx,he⟩ := select_points hh
  have hd := A.rate_zero hx
  have h := (A.at_end elapsed).div hd one_ne_zero
  rw [div_one,time_value A.strength] at h
  apply h.congr'
  filter_upwards [he,hd.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with i hi hp
  rw [Pi.div_apply,hi,mul_div_cancel_left₀ _ (ne_of_gt hp)]

/-- The rescaled terminal speed tends to a positive number. -/
lemma scaled_speed :
    Tendsto (fun i => (p i).ε^3 * (p i).u (p i).T) L
      (𝓝 (s / (3 * lam * √(2/s) * (5 * π / 32)))) := by
  have hs := A.strength
  have hl := A.grav
  have hp : 0 < 3 * lam * √(2/s) * (5 * π / 32) := by positivity
  apply (A.impulse.div A.W_limit hp.ne').congr'
  filter_upwards [A.W_limit.eventually (lt_mem_nhds hp)] with i hi
  rw [Pi.div_apply,← mul_assoc,mul_div_cancel_right₀ _ (ne_of_gt hi)]

end Family
end ThreeBody.Release.Power
