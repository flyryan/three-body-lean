module

public import ThreeBody.PowerTerminal

/-! # The sixth power of the initial close fraction, with sharp constant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power
variable {ι : Type*} {L : Filter ι} {s lam Tmax : ℝ}

lemma torque_value (hs : 0 < s) (lam : ℝ) :
    3 * lam * (√(2*s) * (5*π/32)) / s = 3 * lam * √(2/s) * (5*π/32) := by
  have h : √(2*s) / s = √(2/s) := by
    rw [show 2/s = 2*s / s^2 by field_simp,
      Real.sqrt_div (by positivity : 0 ≤ 2*s), Real.sqrt_sq hs.le]
  rw [← h]
  ring

lemma gap_value (hs : 0 < s) (lam : ℝ) :
    2 * s * ((3 * lam * √(2/s) * (5*π/32)) / s)^2 =
      (15 * π * lam / (16*s))^2 := by
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2/s)]
  field_simp
  ring

namespace Family
variable {p : ι → Track} {d : ι → ℝ} (A : Family L p s lam Tmax d)
include A

theorem W_limit : Tendsto (fun i => (p i).W (p i).T) L
    (𝓝 (3 * lam * √(2/s) * (5 * π / 32))) := by
  have hu := moment_limit A.strength A.upper_field A.speed_top
  have hl := moment_limit A.strength A.lower_field A.speed_top
  have hlo := A.tol.const_sub (3*lam)
  have hhi := A.tol.const_add (3*lam)
  have h₁ := ((hlo.mul hl).div A.upper_field A.strength.ne').sub
    ((hlo.mul A.loss_zero).mul_const Tmax)
  have h₂ := (hhi.mul hu).div A.lower_field A.strength.ne'
  rw [sub_zero,mul_zero,zero_mul,sub_zero,torque_value A.strength] at h₁
  rw [add_zero,torque_value A.strength] at h₂
  exact h₁.squeeze' h₂ (A.bounds.mono fun _ B => B.W_lower)
    (A.bounds.mono fun _ B => B.W_upper)

theorem gap_limit : Tendsto (fun i => (p i).a (p i).T / (p i).ε ^ 6) L
    (𝓝 ((15 * π * lam / (16 * s)) ^ 2)) := by
  have h := A.end_energy.mul ((A.W_limit.div A.impulse A.strength.ne').pow 2)
  rw [gap_value A.strength] at h
  apply h.congr'
  filter_upwards [A.impulse.eventually (lt_mem_nhds A.strength)] with i hi
  have hn : (p i).ε^3 * ((p i).u (p i).T * (p i).W (p i).T) ≠ 0 := ne_of_gt hi
  obtain ⟨he,hu,hw⟩ : (p i).ε ≠ 0 ∧ (p i).u (p i).T ≠ 0 ∧ (p i).W (p i).T ≠ 0 := by
    simp only [ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0),
      not_or] at hn
    exact hn
  simp only [Pi.div_apply]
  field_simp

end Family

/-- At the focus the normalized gap has a sixth-order zero. The only
uniformity required is a common upper bound for time and uniform convergence
of the three scalar coefficients on the moving open intervals. -/
theorem power_limit {ι : Type*} {L : Filter ι} {P : ι → Track} {s lam Tmax : ℝ}
    (hs : 0 < s) (hl : 0 < lam)
    (hp : ∀ᶠ i in L, Law (P i) ∧ (P i).T ≤ Tmax)
    (he : Tendsto (fun i => (P i).ε) L (𝓝 0))
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close (P i) s lam δ) :
    Tendsto (fun i => (P i).a (P i).T / (P i).ε ^ 6) L
      (𝓝 ((15 * π * lam / (16 * s)) ^ 2)) ∧
    Tendsto (fun i => (P i).W (P i).T) L
      (𝓝 (3 * lam * Real.sqrt (2 / s) * (5 * π / 32))) := by
  have A := family_of_close hs hl hp he hc
  exact ⟨A.gap_limit, A.W_limit⟩

end ThreeBody.Release.Power
