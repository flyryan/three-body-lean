module

public import ThreeBody.SpaceFlyoutCoulombImpactJetSignal

/-! # Returning from normalized acceleration to the coefficient of inertia -/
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
lemma impulse_response (j : RecordAt p s) (k : RecordAt q t)
    (hr : deriv p s/2=deriv q t/2)
    (hl : Lead n (fun u => sample p s u-sample q t u) a) :
    Lead (n+1) (fun u => impulse p s u-impulse q t u) (3*a/(n+1)) := by
  have h := j.impulse_limit.sub k.impulse_limit
  rw [hr,sub_self] at h
  apply (hl.factor (c:=3)).integrate h
  filter_upwards [j.impulse_rate,k.impulse_rate] with u hu hv
  simpa only [mul_sub] using hu.fun_sub hv

lemma inertia_response (j : RecordAt p s) (k : RecordAt q t)
    (h₀ : p s=q t) (hr : deriv p s/2=deriv q t/2)
    (hl : Lead n (fun u => sample p s u-sample q t u) a) :
    Lead (n+4) (fun u => chart p s u-chart q t u) (18*a/((n+1)*(n+4))) := by
  have hb : Lead 2 (fun u => u^2) 1 := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (div_self (pow_ne_zero _ (show u≠0 from hu))).symm
  have hw := ((impulse_response j k hr hl).prod hb).factor (c:=6)
  have hv : Tendsto (fun u => chart p s u-chart q t u) (𝓝[≠] 0) (𝓝 0) := by
    have hh := (j.analytic.continuousAt.tendsto.sub k.analytic.continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    simpa only [chart,zero_pow (by decide : 3≠0),add_zero,h₀,sub_self] using hh
  have hd : ∀ᶠ u in 𝓝[≠] (0:ℝ), HasDerivAt (fun u => chart p s u-chart q t u)
      (6*((impulse p s u-impulse q t u)*u^2)) u := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds j.velocity,mem_nhdsWithin_of_mem_nhds k.velocity,
      mem_nhdsWithin_of_mem_nhds j.analytic.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds k.analytic.eventually_analyticAt] with u hu hv h₁ h₂
    convert! h₁.hasStrictDerivAt.hasDerivAt.fun_sub h₂.hasStrictDerivAt.hasDerivAt using 1
    rw [hu,hv]
    ring
  convert! hw.integrate hv hd using 1
  push_cast
  simp only [div_eq_mul_inv,mul_inv,mul_one,show (n:ℝ)+1+2+1=n+4 by ring]
  ring

lemma jet_iff_read (j : RecordAt p s) (k : RecordAt q t) :
    Jet (n+4) p s q t ↔ p s=q t ∧ deriv p s/2=deriv q t/2 ∧
      Lead n (fun u => sample p s u-sample q t u) 0 := by
  refine ⟨fun h => ⟨h.size,h.rate j k,h.read j k⟩,?_⟩
  rintro ⟨h₀,hr,hl⟩
  have h := inertia_response j k h₀ hr hl
  rw [mul_zero,zero_div] at h
  exact (jet_flat j.analytic k.analytic).mpr (flat_of_little (j.analytic.sub k.analytic) h)

end Impact

end Tidal.LongRange

end ThreeBody.Space
