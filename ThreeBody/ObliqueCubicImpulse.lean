module

public import ThreeBody.ObliqueCubicClock

/-! # The cubic correction to the final scaled spin -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma first_value (P : Track) (hs : 0 < s) (lam M : ℝ) :
    firstDrive P lam M (Power.second.value s) (Power.third.value s) =
      3*lam*√(2/s)*(5*π/32) * (P.C 0 + 7*M*P.ε/16) := by
  unfold firstDrive Power.Kernel.value
  rw [show Power.second.mass = 5*π/32 by rfl,Power.third_mass,← Power.torque_value hs]
  ring

lemma high_value (hs : 0 < s) (lam M v : ℝ) :
    highDrive lam M v (Power.third.value s) (Power.fourth.value s) (fifth.value s) =
      3*lam*√(2/s)*(5*π/32) * correction M v := by
  unfold highDrive Power.Kernel.value correction
  rw [Power.third_mass,Power.fourth_mass,fifth_mass,← Power.torque_value hs]
  ring

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A


lemma high_clocks {x : ι → ℝ} (hx : ∀ᶠ i in L, Probe (p i) (x i)) (v : ℝ) :
    Tendsto (fun i => highDrive lam M v (Power.third.clock s ((p i).u (x i)))
        (Power.fourth.clock s ((p i).u (x i))) (fifth.clock s ((p i).u (x i))))
      L (𝓝 (3*lam*√(2/s)*(5*π/32) * correction M v)) := by
  have hu := A.speed_top hx
  rw [← high_value A.strength]
  exact ((((Power.third.clock_limit A.strength).comp hu).const_mul (-(15/2)*lam*M*v^2)).add
    (((Power.fourth.clock_limit A.strength).comp hu).const_mul (-(15/8)*lam*(1+3*M^2)*v))).add
      (((fifth.clock_limit A.strength).comp hu).const_mul (-(15/16)*lam*M*(1+M^2)))

/-- The ratio C₀/ε can converge to any finite value. The underlying torque
is evaluated at the evolving angle, even during a rapid turn at the end. -/
theorem cubic_impulse (G : Profiles L p lam M)
    (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v)) :
    Tendsto (fun i => (torque (p i) - 3*lam*√(2/s)*(5*π/32) *
      ((p i).C 0 + 7*M*(p i).ε/16))/(p i).ε^3)
      L (𝓝 (3*lam*√(2/s)*(5*π/32) * correction M v)) := by
  obtain ⟨x,hx⟩ := A.select_probe
  have h₁ := (A.remove_scale hv).const_mul (3*lam)
  have h₂ := A.thin.mul_const (3*lam*M/2)
  have hh := (((A.cubic_spin_error hx).add (A.cubic_error G hv hx)).sub
    ((h₁.mul (A.tail_zero Power.second hx)).add (h₂.mul (A.tail_zero Power.third hx)))).add
      (A.high_clocks hx v)
  simp only [mul_zero,zero_add,sub_zero] at hh
  apply hh.congr'
  filter_upwards with i
  rw [← first_value (p i) A.strength]
  unfold cubicError firstDrive lastH torque
  ring

end Window

end ThreeBody.Release.Oblique
