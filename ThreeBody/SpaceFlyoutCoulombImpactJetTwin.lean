module

public import ThreeBody.SpaceFlyoutCoulombImpactThirteen

/-! # Recovering the required precision at all collision angles -/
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
lemma Site.transfer (j : Site M e D f τ) (m n : ℕ)
    (h : Lead (2*m+3*n) (chart p τ) 0) :
    Tendsto (fun t => p t/(lengthAt f t^m*(t-τ)^n)) (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨x,hx,he⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  have hg := (show Tendsto (fun u => lengthAt f (τ+u^3)/u^2) (𝓝[≠] 0) (𝓝 x)
    from j.gap_lead he).pow m
  have hh := Tendsto.div h hg (pow_ne_zero m hx.ne')
  rw [zero_div] at hh
  rw [←cube_away τ,tendsto_map'_iff]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,(cube_punctured τ).eventually j.arc.gap] with u hu hg
  have hn : u≠0 := hu
  simp only [Pi.div_apply,Function.comp_apply,chart,add_sub_cancel_left,pow_add,pow_mul,div_pow]
  field_simp

lemma Jet.acceleration (h : Jet 16 p τ q τ) (j : RecordAt p τ) (k : RecordAt q τ) :
    Lead 10 (chart (fun t => sensor p t-sensor q t) τ) 0 := by
  have hl := Jet.read (n:=12) j k h
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn : u≠0 := hu
  rw [sample,sample,chart]
  field_simp

/-- The three pointwise error hypotheses used in the comparison
follow from equality of sixteen orders of the scalar record. -/
theorem Jet.twin (h : Jet 16 (inertiaAt M f) τ (inertiaAt M f') τ)
    (j : RecordAt (inertiaAt M f) τ) (k : RecordAt (inertiaAt M f') τ)
    (hj : Sight M e D f τ d) (hk : Sight M e D' f' τ w) :
    Twin M e D f d D' f' w τ := by
  have h₀ := (jet_flat j.analytic k.analytic).mp h
  have hp : Lead 16 (chart (inertiaAt M f) τ-chart (inertiaAt M f') τ) 0 :=
    h₀.little (j.analytic.sub k.analytic)
  have hv := Jet.impulse_small (n:=12) j k h
  exact ⟨hj,hk,(h.mono (by decide : 13≤16)).nine j k hj.toSite hk.toSite,
    hj.transfer (p:=fun t => inertiaAt M f t-inertiaAt M f' t) 2 2 (hp.lower (by decide : 10<16)),
    by simpa only [pow_one] using hj.transfer (p:=fun t => dilationAt M f t-dilationAt M f' t) 2 1 (hv.lower (by decide : 7<13)),
    hj.transfer (p:=fun t => sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)
      2 2 (h.acceleration j k)⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
