module

public import ThreeBody.ObliqueImpulseClock

/-! # Impulse expansion uniform in the release angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma moments_factor (P : Track) (hs : 0 < s) (lam M : ℝ) :
    quadRate P lam * Power.second.value s + P.ε * octRate P lam M * Power.third.value s =
      3*lam*√(2/s)*(5*π/32) * factor P M := by
  unfold quadRate octRate factor Power.Kernel.value
  rw [show Power.second.mass = 5*π/32 by rfl,Power.third_mass]
  linear_combination (P.C 0 + P.ε*(7*M/16)*(1-5*P.C 0^2)) * Power.torque_value hs lam

def torque (P : Track) := endpointSpin P / (P.ε^3 * P.S 0)

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

/-- No assumption on the limiting slope, cosine or sine. Even an arbitrarily
small initial sine is allowed, provided each track is initially nonflat. -/
theorem impulse_expansion :
    Tendsto (fun i => (endpointSpin (p i) / ((p i).ε^3 * (p i).S 0) -
      3*lam*√(2/s)*(5*π/32) * factor (p i) M) / (p i).ε) L (𝓝 0) := by
  apply A.by_angle
  intro l c _ B
  obtain ⟨x,hx⟩ := B.select_probe
  have hv := B.initial.const_mul (3*lam)
  have hw := B.thin.mul ((((B.initial.pow 2).const_mul 5).const_sub 1).const_mul (3*lam*M/2))
  have hh := ((B.spin_error hx).add (B.impulse_error hx)).sub
    ((hv.mul (B.first_tail Power.second hx)).add (hw.mul (B.first_tail Power.third hx)))
  simp only [mul_zero,zero_add,sub_zero] at hh
  apply hh.congr'
  filter_upwards with i
  rw [← moments_factor (p i) B.strength lam M]
  unfold impulseError lastH quadRate octRate
  ring

end Window

namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

lemma factor_lim : Tendsto (fun i => factor (p i) M) L (𝓝 c) := by
  have hh := A.initial.add ((A.thin.mul_const (7*M/16)).mul
    (((A.initial.pow 2).const_mul 5).const_sub 1))
  rw [zero_mul,zero_mul,add_zero] at hh
  exact hh

lemma torque_lim : Tendsto (fun i => torque (p i)) L (𝓝 (3*lam*√(2/s)*(5*π/32)*c)) := by
  have hh := (A.remove_scale A.impulse_expansion).add
    (A.factor_lim.const_mul (3*lam*√(2/s)*(5*π/32)))
  simpa only [zero_add,sub_add_cancel,torque] using hh

end Angle

end ThreeBody.Release.Oblique
