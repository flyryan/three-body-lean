module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeRead
public import ThreeBody.SpaceFlyoutCoulombImpactJetOrder

/-! # Two-sided physical difference at order twenty -/
@[expose] public section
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Slope

open Lift
open Shooting.Inclined (total)
variable {x : Point 9} {R₀ : ℝ}

/-- Exact order-19 difference, expressed in physical time on both sides. -/
structure Difference (p q : ℝ → ℝ) (t : ℝ) : Prop where
  same : Jet 18 p t q t
  split : ¬Jet 19 p t q t
  limit : ∃ c, reached (10^15) lastFloor c ∧
    Tendsto (fun s => (p s - q s)/((s-t)*|s-t|^(16/3:ℝ))) (𝓝[≠] t) (𝓝 c)

lemma ordinary_power (u : ℝ) : u^3*|u^3|^(16/3:ℝ)=u^19 := by
  rw [abs_pow,←Real.rpow_natCast_mul (abs_nonneg u),
    show ((3:ℕ):ℝ)*(16/3:ℝ)=((16:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    (show Even 16 by decide).pow_abs]
  ring

namespace Root
variable (r₀ : Root x) (j : Launch (one x) M R₀ ℓ τ Q V D f)
    (l : Launch (two x) M R₀ ℓ τ Q' V' D' f')
include j l
include r₀

theorem difference :
    Difference (inertiaAt M f) (inertiaAt M f') τ := by
  have hs := r₀.match18 j l
  refine ⟨hs,r₀.split19 j l,terminal x,r₀.separation,?_⟩
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have h := (jet_flat hp hq).mp hs
  have hh : Tendsto (fun u => (chart (inertiaAt M f) τ u -
      chart (inertiaAt M f') τ u)/u^19) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart (inertiaAt M f) τ u-chart (inertiaAt M f') τ u) 19)) :=
    jet_limit (n:=19) (hp.sub hq) (fun i hi => h i (by omega))
  rw [term_sub hp hq,delta19 j l] at hh
  rw [←cube_away τ,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,ordinary_power,chart] using hh

end Root

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
