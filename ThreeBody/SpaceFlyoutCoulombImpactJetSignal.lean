module

public import ThreeBody.SpaceFlyoutCoulombImpactLeading

/-! # Extracting the acceleration record from finitely many coefficients -/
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
namespace Jet
variable (j : RecordAt p s) (k : RecordAt q t)
include j k

lemma impulse_small (h : Jet (n+4) p s q t) :
    Lead (n+1) (fun u => impulse p s u-impulse q t u) 0 := by
  have hl := ((jet_flat j.analytic k.analytic).mp h).next.little
    (j.analytic.sub k.analytic).deriv
  have he : ∀ᶠ u in 𝓝 (0:ℝ), deriv (chart p s-chart q t) u=
      6*u^2*impulse p s u-6*u^2*impulse q t u := by
    filter_upwards [j.velocity,k.velocity,j.analytic.eventually_analyticAt,
      k.analytic.eventually_analyticAt] with u hp hq h₁ h₂
    rw [deriv_sub h₁.differentiableAt h₂.differentiableAt,hp,hq]
  have hm := hl.div_const 6
  rw [zero_div] at hm
  apply hm.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu h₀
  have hn : u≠0 := h₀
  rw [hu,pow_add,pow_add]
  field_simp

lemma rate (h : Jet (n+4) p s q t) : deriv p s/2=deriv q t/2 := by
  have hl := (impulse_small j k h).limit (Nat.zero_lt_succ _)
  exact sub_eq_zero.mp (tendsto_nhds_unique (j.impulse_limit.sub k.impulse_limit) hl)

lemma read (h : Jet (n+4) p s q t) :
    Lead n (fun u => sample p s u-sample q t u) 0 := by
  have hl := ((jet_flat j.analytic k.analytic).mp h).next.next.little
    (j.analytic.sub k.analytic).deriv.deriv
  have he : deriv (chart p s-chart q t) =ᶠ[𝓝 0]
      deriv (chart p s)-deriv (chart q t) := by
    filter_upwards [j.analytic.eventually_analyticAt,k.analytic.eventually_analyticAt] with u h₁ h₂
    exact deriv_sub h₁.differentiableAt h₂.differentiableAt
  have hg : ∀ᶠ u in 𝓝[≠] (0:ℝ), deriv (deriv (chart p s-chart q t)) u=
      (12*u*impulse p s u+18*u^2*sample p s u)-
      (12*u*impulse q t u+18*u^2*sample q t u) := by
    filter_upwards [he.deriv.filter_mono nhdsWithin_le_nhds,j.acceleration,k.acceleration,
      j.analytic.deriv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      k.analytic.deriv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with u hh hp hq h₁ h₂
    rw [hh,deriv_sub h₁.differentiableAt h₂.differentiableAt,hp,hq]
  have hm := (hl.sub (Tendsto.const_mul 12 (impulse_small j k h))).div_const 18
  rw [mul_zero,sub_zero,zero_div] at hm
  apply hm.congr'
  filter_upwards [hg,self_mem_nhdsWithin] with u hu h₀
  have hn : u≠0 := h₀
  rw [hu,pow_add,pow_succ]
  field_simp
  ring

end Jet

end Impact

end Tidal.LongRange

end ThreeBody.Space
