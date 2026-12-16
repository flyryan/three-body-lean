module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeReading

/-! # Different conserved quantities and two-sided physical separation -/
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
namespace Free

open Lift
open Shooting.Inclined (total)
variable {side : Bool} {x : Point 12} {R₀ S₀ ℓ₀ : ℝ}

/-- A two-sided order 26 certificate in ordinary time. -/
structure Difference (side : Bool) (p q : ℝ → ℝ) (t : ℝ) : Prop where
  same : Jet 25 p t q t
  split : ¬Jet 26 p t q t
  limit : ∃ c, reached (10^15) (lastFloor side) c ∧
    Tendsto (fun s => (p s - q s)/|s-t|^(26/3:ℝ)) (𝓝[≠] t) (𝓝 c)

lemma ordinary_power (u : ℝ) : |u^3|^(26/3:ℝ)=u^26 := by
  rw [abs_pow,←Real.rpow_natCast_mul (abs_nonneg u),
    show ((3:ℕ):ℝ)*(26/3:ℝ)=((26:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    (show Even 26 by decide).pow_abs]

namespace Root
variable (r₀ : Root side x) (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f')
include j l

lemma energies : M.energyOf Q V = energyA x ∧ N.energyOf Q' V' = energyB x := by
  rw [j.run.total,l.run.total]
  simp only [Lift.energy,energyA,energyB,gA,datumA,datumB,one_mul,and_self]

include r₀

theorem spin_order :
    0 < ‖total N Q' V'‖^2 ∧ ‖total N Q' V'‖^2 < ‖total M Q V‖^2 := by
  rw [j.vector,l.vector,j.allowed.angular_sq,l.allowed.angular_sq]
  simpa [Lift.spin,datumA,datumB] using And.intro r₀.signs.speed r₀.signs.slower

theorem difference :
    Difference side (inertiaAt M f) (inertiaAt N f') τ := by
  have hs := r₀.match25 j l
  refine ⟨hs,r₀.split26 j l,terminal x,r₀.separation,?_⟩
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have h := (jet_flat hp hq).mp hs
  have hh : Tendsto (fun u => (chart (inertiaAt M f) τ u -
      chart (inertiaAt N f') τ u)/u^26) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart (inertiaAt M f) τ u-chart (inertiaAt N f') τ u) 26)) :=
    jet_limit (n:=26) (hp.sub hq) (fun i hi => h i (by omega))
  rw [term_sub hp hq,delta26 j l] at hh
  rw [←cube_away τ,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,ordinary_power,chart] using hh

end Root

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
