module

public import ThreeBody.SpaceFlyoutCoulombImpactOrbitChart
public import ThreeBody.SpaceFlyoutCoulombImpactSeriesEuler

/-! # Removing the quadratic zero from the inner relative position -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
lemma divide_double (hx : AnalyticAt ℝ X 0) (hz : X 0=0)
    (h : Tendsto (fun u : ℝ => (u^2)⁻¹ • X u) (𝓝[≠] 0) (𝓝 x)) :
    ∃ Y : ℝ → E, AnalyticAt ℝ Y 0 ∧ Y 0=x ∧ ∀ u, X u = (u^2) • Y u := by
  have id₁ (u : ℝ) : u • dslope X 0 u = X u := by
    simpa only [sub_zero] using sub_smul_dslope_of_zero hz u
  have h₁ := hx.dslope 0
  have he : dslope X 0 0 = 0 := by
    have hu : Tendsto (fun u : ℝ => u) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl := hu.smul h
    rw [zero_smul] at hl
    refine tendsto_nhds_unique (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hl.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu'
    have hn : u≠0 := hu'
    rw [←id₁ u,smul_smul,smul_smul,show u*(u^2)⁻¹*u=1 by field_simp,one_smul]
  have hf (u : ℝ) : X u = (u^2) • dslope (dslope X 0) 0 u := by
    have hh := sub_smul_dslope_of_zero he u
    rw [sub_zero] at hh
    rw [sq,mul_smul,hh,id₁]
  refine ⟨_,h₁.dslope 0,?_,hf⟩
  apply tendsto_nhds_unique ((h₁.dslope 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [hf u,inv_smul_smul₀ (pow_ne_zero 2 (show u≠0 from hu))]

lemma raw_limit (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2) :
    Tendsto (fun u : ℝ => (u^2)⁻¹ • pair (f (τ+u^3))) (𝓝[≠] 0) (𝓝 (ℓ • d)) := by
  have hh := Tendsto.smul (j.gap_lead hl) (j.ray.comp (cube_punctured τ))
  apply hh.congr'
  filter_upwards [(cube_punctured τ).eventually j.arc.gap] with u hu
  simp only [Function.comp_apply,smul_smul]
  change 0 < lengthAt f (τ+u^3) at hu
  rw [show lengthAt f (τ+u^3)/u^2*(lengthAt f (τ+u^3))⁻¹=(u^2)⁻¹ by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hu.ne',one_mul]]

lemma inner_chart (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) :
    ∃ X : ℝ → E, AnalyticAt ℝ X 0 ∧ X 0=ℓ • d ∧
      ∀ u, pair (f (τ+u^3)) = (u^2) • X u := by
  refine divide_double (X:=fun u => pair (f (τ+u^3))) ?_ ?_ (raw_limit j hl)
  · have h := positions H ho j.here
    exact (h.contDiffAt.snd.snd.sub h.contDiffAt.snd.fst).analyticAt
  simp only [zero_pow (by decide : 3≠0),add_zero]
  exact norm_eq_zero.mp j.zero

lemma outer_chart (j : Site M e D f τ)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) :
    AnalyticAt ℝ (fun u : ℝ => jacobi M f (τ+u^3)) 0 := by
  have h := positions H ho j.here
  apply ContDiffAt.analyticAt
  unfold jacobi Flyout.offset pair
  exact (h.contDiffAt.fst.sub h.contDiffAt.snd.fst).sub
    ((analyticAt_const (v:=right M)).contDiffAt.smul (h.contDiffAt.snd.snd.sub h.contDiffAt.snd.fst))

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
