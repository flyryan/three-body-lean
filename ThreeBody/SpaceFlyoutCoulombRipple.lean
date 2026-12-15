module

public import ThreeBody.SpaceFlyoutCoulombRock

/-! # Mean-zero leading fluctuation at the exceptional transverse offset -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile profile_cont)
variable {ν : ℝ}

variable (g : Frame M f)

def ripple₄ (t : ℝ) := drop g * Average.oscillation g.axis g.periodRate g.angle t +
  (bias M*g.axis^3/g.periodRate)*Average.primitive cube (g.periodRate*t+g.angle)

lemma Frame.model_eq (t : ℝ) :
    g.model t = g.axis*profile (g.periodRate*t+g.angle) := rfl

lemma Frame.centered_mode (hz : projected M g.axis g.B g.d = 0) (t : ℝ) :
    modeWeight g (g.model t) =
      drop g*(g.model t^2-5/2*g.axis^2)+
        bias M*g.axis^3*cube (g.periodRate*t+g.angle) := by
  rw [modeWeight,dip,cube,g.model_eq,drop,bias]
  rw [projected] at hz
  linear_combination (5/2*g.axis^2)*hz

lemma Frame.ripple₄_rate (hz : projected M g.axis g.B g.d = 0) (t : ℝ) :
    HasDerivAt (ripple₄ g) (modeWeight g (g.model t)) t := by
  have hc := ((Average.slope cube_cont (g.periodRate*t+g.angle)).comp t
    (((hasDerivAt_id' t).const_mul g.periodRate).add_const g.angle)).const_mul
    (bias M*g.axis^3/g.periodRate)
  have hh := ((Average.oscillation_rate g.axis g.angle t g.rate_pos).const_mul (drop g)).add hc
  convert! hh using 1
  rw [g.centered_mode hz,g.model_eq]
  have := g.rate_pos
  field_simp

lemma Frame.ripple₄_bound : ∃ b, ∀ t, |ripple₄ g t| ≤ b := by
  obtain ⟨c,hc⟩ := cube_bound
  refine ⟨|drop g| * (|g.axis^2/g.periodRate| * 4)+|bias M*g.axis^3/g.periodRate| * c,?_⟩
  intro t
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (bias M*g.axis^3/g.periodRate)]
  exact add_le_add (mul_le_mul_of_nonneg_left (Average.bounded_oscillation _ _ _ _)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _))

lemma Frame.ripple₄_cancels (x : E) : Cancels (fun t => ripple₄ g t • x) := by
  have h₁ := cancels_scalar wave_cont wave_bound g.rate_pos
    (drop g*(g.axis^2/g.periodRate)) g.angle x
  have h₂ := cancels_scalar osc3_cont osc3_bound g.rate_pos
    (bias M*g.axis^3/g.periodRate) g.angle x
  simpa only [ripple₄,Average.oscillation,mul_assoc,add_smul] using h₁.add h₂

end Tidal.LongRange

end ThreeBody.Space
