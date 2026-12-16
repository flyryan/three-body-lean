module

public import ThreeBody.SpaceFlyoutCoulombImpactJetOrder

/-! # The regularized scalar acceleration -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
lemma cube_map (τ : ℝ) : map (fun u : ℝ => τ+u^3) (𝓝 (0:ℝ))=𝓝 τ := by
  have hs : StrictMono (fun u : ℝ => τ+u^3) :=
    fun _ _ h => add_lt_add_right ((show Odd 3 by decide).strictMono_pow h) _
  have hh := Signal.clock_map (φ:=fun u : ℝ => τ+u^3)
    (continuous_const.add (continuous_id.pow 3)).continuousOn (hs.strictMonoOn _)
    (univ_mem (f:=𝓝 (0:ℝ)))
  simpa only [zero_pow (by decide : 3≠0),add_zero] using hh

lemma cube_away (τ : ℝ) : map (fun u : ℝ => τ+u^3) (𝓝[≠] (0:ℝ))=𝓝[≠] τ := by
  have he : {(0:ℝ)}ᶜ = (fun u : ℝ => τ+u^3) ⁻¹' {τ}ᶜ := by ext u; simp
  rw [he,nhdsWithin,map_inf_principal_preimage,cube_map]
  rfl

lemma cube_near (τ : ℝ) : Tendsto (fun u : ℝ => τ+u^3) (𝓝 (0:ℝ)) (𝓝 τ) :=
  (cube_map τ).le

lemma cube_punctured (τ : ℝ) : Tendsto (fun u : ℝ => τ+u^3) (𝓝[≠] 0) (𝓝[≠] τ) :=
  (cube_away τ).le

lemma cube_diff (τ u : ℝ) :
    HasDerivAt (fun t : ℝ => τ+t^3) (3*u^2) u := by
  simpa using (hasDerivAt_pow 3 u).const_add τ

/-- A scalar record near one time. The second derivative is only
required away from the center of the chart. -/
structure RecordAt (p : ℝ → ℝ) (τ : ℝ) : Prop where
  analytic : AnalyticAt ℝ (chart p τ) 0
  first : ∀ᶠ t in 𝓝 τ, HasDerivAt p (2*(deriv p t/2)) t
  slope : ContinuousAt (fun t => deriv p t/2) τ
  second : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun s => deriv p s/2) (sensor p t) t

lemma recordAt (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) (ht : τ ∈ D) :
    RecordAt (inertiaAt M f) τ := by
  refine ⟨analytic_chart H ho ht,?_,(dilated H.flight ht).2,?_⟩
  · filter_upwards [H.flight.isOpen.mem_nhds ht] with t h
    exact (dilated H.flight h).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds ht),
    (H.flight.laws _ ht).isolated] with t h h'
  rw [sensor_eq H.flight h h']
  exact Echo.dilation_rate H.flight h h'

def impulse (p : ℝ → ℝ) (τ u : ℝ) := deriv p (τ+u^3)/2

/-- The measured acceleration rescaled to a bounded signal at a binary. -/
def sample (p : ℝ → ℝ) (τ u : ℝ) := u^2*sensor p (τ+u^3)

lemma RecordAt.velocity (j : RecordAt p τ) : ∀ᶠ u in 𝓝 (0:ℝ),
    deriv (chart p τ) u=6*u^2*impulse p τ u := by
  filter_upwards [(cube_near τ).eventually j.first] with u hu
  have hh : HasDerivAt (chart p τ) (2*(deriv p (τ+u^3)/2)*(3*u^2)) u :=
    hu.comp u (cube_diff τ u)
  rw [hh.deriv,impulse]
  ring

lemma RecordAt.impulse_limit (j : RecordAt p τ) :
    Tendsto (impulse p τ) (𝓝[≠] 0) (𝓝 (deriv p τ/2)) :=
  (j.slope.tendsto.comp (cube_near τ)).mono_left nhdsWithin_le_nhds

lemma RecordAt.impulse_rate (j : RecordAt p τ) : ∀ᶠ u in 𝓝[≠] (0:ℝ),
    HasDerivAt (impulse p τ) (3*sample p τ u) u := by
  filter_upwards [(cube_punctured τ).eventually j.second] with u hu
  have hh := hu.comp u (cube_diff τ u)
  rw [show 3*sample p τ u=sensor p (τ+u^3)*(3*u^2) by rw [sample]; ring]
  exact hh

lemma RecordAt.acceleration (j : RecordAt p τ) : ∀ᶠ u in 𝓝[≠] (0:ℝ),
    deriv (deriv (chart p τ)) u = 12*u*impulse p τ u+18*u^2*sample p τ u := by
  have he : deriv (chart p τ) =ᶠ[𝓝 0] fun u => 6*u^2*impulse p τ u := j.velocity
  filter_upwards [j.impulse_rate,he.deriv.filter_mono nhdsWithin_le_nhds] with u hu hv
  rw [hv]
  have hh := ((hasDerivAt_pow 2 u).const_mul 6).fun_mul hu
  refine hh.deriv.trans ?_
  norm_num
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
