import FastLapSlice

/-! The physical polynomial evaluation is differentiable wherever used. -/
namespace Three.FastFlow
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase FastSlide


/-- Newtonian derivatives in the straight test direction at each nearby
physical point. No condition is imposed at the added face itself. -/
def Tracks (A : PoleClock.Field PoleEllipse.State) (m : Data) (read : Space → RealPhase.State)
    (f : Phase) :=
  ∀ x ∈ A.O, ∀ᶠ w in 𝓝 ((0:ℝ),x), 0 < w.1 → ∀ c : ℝ,
    HasDerivAt (fun r => observe (read (step A c w r)) f)
      (c * observe (read w) (m.derivative f)) 0

lemma smooth (p : Site) (f : Phase) (x : PoleEllipse.State) (a : x ∈ p.O) :
    ∀ᶠ w in 𝓝 ((0:ℝ),x), p.Legal w →
      DifferentiableAt ℝ (fun y => observe (p.phase y) f) w := by
  obtain ⟨d,F,h,t⟩ := p.reduces f
  filter_upwards [(h.analytic a).eventually_analyticAt] with w g k
  have t₁ : DifferentiableAt ℝ (fun z : Space => z.1 ^ d) w := by fun_prop
  have n : w.1 ^ d ≠ 0 := pow_ne_zero d k.sign.ne'
  have q : DifferentiableAt ℝ F w := g.differentiableAt
  have r : DifferentiableAt ℝ (fun z : Space => F z / z.1^d) w := by fun_prop (disch := exact n)
  apply r.congr_of_eventuallyEq
  filter_upwards [Site.legal_open k] with y j
  rw [t _ j,mul_div_cancel_left₀ _ (pow_ne_zero _ j.sign.ne')]

end
end Three.FastFlow
