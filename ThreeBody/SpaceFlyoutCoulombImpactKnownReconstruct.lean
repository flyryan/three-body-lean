module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownRoot

/-! # Realizing both signs at the same fixed mass list. -/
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
namespace Resolution

namespace Locator
namespace Room
variable (j : Room (curvature M) (offset M) t) (hl : 0<ℓ) (hk : 1<curvature M)
include j hl hk

lemma shift : (seed M ℓ t).skew=contrast M := by
  have hv := (j.valid hl hk).vne
  have ht := j.time.ne'
  let v₀ := (seed M ℓ t).v
  change v₀ ≠ 0 at hv
  change -t*(-(contrast M*v₀)/t)/v₀ = _
  field_simp

lemma mix : (seed M ℓ t).mixing=left M*right M := by
  have hv := (j.valid hl hk).vne
  have ht := j.time.ne'
  have hs := (bent M).mp hk
  let v₀ := (seed M ℓ t).v
  change v₀ ≠ 0 at hv
  change (curvature M*t^2-(-t)^2)*(-(contrast M*v₀)/t)^2/v₀^2=_
  unfold curvature
  field_simp
  ring

lemma standard (hc : ℓ^3=9*gm M/2) : Standard M ℓ (seed M ℓ t) := by
  let d₀ := seed M ℓ t
  have hv := j.valid hl hk
  have hℓ := physical_scale hv (M:=M) rfl (j.shift hl hk) (j.mix hl hk) rfl hl hc
  have h := j.ledger ℓ
  have hb := (h.affordable hv j.spread).mpr j.capacity
  have he : d₀.sqU+d₀.sqV<1/36 := by
    rw [show d₀.sqU=_ from h.center,show d₀.sqV=_ from h.spread]
    exact j.narrow
  exact ⟨⟨hv,hv.possible hb he rfl rfl (by norm_num),
    hv.possible hb he rfl rfl (by norm_num),ℓ,ℓ,hℓ⟩,hℓ,le_rfl⟩

omit hl in
theorem admits : Admits M 17 := by
  obtain ⟨L,hL,he⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  exact ⟨_,(j.standard hL hk he).toFits,
    (j.ledger L).levels j.time j.early (curvature_pos M)⟩

end Room
end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
