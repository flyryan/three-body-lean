module

public import ThreeBody.SpaceFlyoutCoulombWaveform

/-! # Scalar reconstructions from two late delay streams without known masses -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
/-- A straight trend means both delayed streams settle. The two limits are
not required a priori to correspond to the same quadratic coefficient. -/
def Level (h : ℝ) (p : ℝ → ℝ) :=
  (∃ b, Tendsto (bend h p) atTop (𝓝 b)) ∧
  (∃ c, Tendsto (bend (√2*h) p) atTop (𝓝 c))

/-- A model of the observed scalar function. No state vectors, masses,
velocities or gravitational parameters occur in the predicate. -/
structure Model (h : ℝ) (p : ℝ → ℝ) (a k e : ℝ) (q : ℝ → ℝ) : Prop where
  first : Tendsto (bend h (fun t => p t-q t)) atTop (𝓝 (2*a*h^2))
  second : Tendsto (bend (√2*h) (fun t => p t-q t)) atTop (𝓝 (2*a*(√2*h)^2))
  signal : Pulse (4*e-2*a) k q

theorem Apart.model (j : Apart M e D f W) (hh : 0 < h) :
    Model h (inertiaAt M f) (Echo.leading M W) (Echo.coefficient M) e (inside M f) := by
  have hg : (fun t => inertiaAt M f t-inside M f t) = outerSize M f := by
    funext t
    rw [size_eq,add_sub_cancel_left]
  refine ⟨?_,?_,j.pulse⟩ <;> rw [hg] <;> exact bend_converges j.outer_rates j.curvature
    (by positivity)

lemma constant_pulse (hk : 0 < k) : Pulse (-k) k (fun _ => 1) := by
  have he : deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 :=
    funext fun x => (hasDerivAt_const x (1:ℝ)).deriv
  refine ⟨hk,Eventually.of_forall fun _ => zero_le_one,
    ⟨1,zero_le_one,Eventually.of_forall fun _ => by simp⟩,?_,
    fun _ => True,fun _ => 0,?_,tendsto_const_nhds,?_⟩
  · rw [he]
    exact Eventually.of_forall fun _ => ⟨differentiableAt_const _,continuousAt_const⟩
  · intro T u _
    exact ⟨u+1,by linarith,fun _ _ => trivial⟩
  · filter_upwards with t
    simp only [curve,Real.sqrt_one,div_one,neg_add_cancel,add_zero,he]
    exact fun _ => ⟨zero_lt_one,hasDerivAt_const t _⟩

lemma Pulse.resting (j : Pulse b k p) (hh : Calm p) : Constant b k p := by
  have hc := calm_limit (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ)))
  exact outside j (constant_pulse (add_pos j.pos zero_lt_one)) (hh.sub hc)
    (fun he => by linarith only [he.1])

lemma delayed_of_residual
    (h₀ : Tendsto (bend h p) atTop (𝓝 a))
    (h₁ : Tendsto (bend h (fun t => p t-q t)) atTop (𝓝 b)) :
    Tendsto (bend h q) atTop (𝓝 (a-b)) := by
  rw [sub_bend] at h₁
  exact (h₀.sub h₁).congr fun _ => by ring

lemma Model.resting (j : Model h p a k e q) (hh : 0 < h) (hl : Level h p) :
    Constant (4*e-2*a) k q := by
  obtain ⟨⟨_,h₁⟩,_,h₂⟩ := hl
  exact j.signal.resting (calm_pair j.signal.tame hh
    (j.signal.bounded.affine (delayed_of_residual h₁ j.first)).2
    (j.signal.bounded.affine (delayed_of_residual h₂ j.second)).2)

end Echo

end Tidal.LongRange

end ThreeBody.Space
