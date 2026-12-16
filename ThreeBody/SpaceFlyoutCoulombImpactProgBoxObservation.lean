module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxReading

/-! # Exactly two candidates at degree 23 and the two-sided eighth-power difference -/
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
open Lift
open Shooting.Inclined (total)
variable {side : Bool} {x : Point 11} {R₀ S₀ ℓ₀ : ℝ}

/-- Degree 24 of the contact chart is precisely the eighth power
of the physical time offset. Here the two-sided limit is nonzero. -/
structure Difference (side : Bool) (p q : ℝ → ℝ) (t : ℝ) : Prop where
  same : Jet 23 p t q t
  split : ¬Jet 24 p t q t
  limit : ∃ c, reached (10^15) (lastFloor side) c ∧
    Tendsto (fun s => (p s - q s)/(s-t)^8) (𝓝[≠] t) (𝓝 c)

namespace Root
variable (r₀ : Root side x) (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f')
include j l

lemma energy : M.energyOf Q V=N.energyOf Q' V' := by rw [j.run.total,l.run.total]; rfl

lemma momentum : total M Q V=total N Q' V' := by rw [j.vector,l.vector]; rfl

include r₀

theorem count : SplitAt j.trial l.trial 23 := by
  refine at_first_difference (by decide) j.hit
    ⟨r₀.match23 j l,(energy j l).symm,?_⟩ (r₀.split24 j l)
  change spinSquare N Q' V'=spinSquare M Q V
  rw [spinSquare,spinSquare,momentum j l]

theorem difference :
    Difference side (inertiaAt M f) (inertiaAt N f') τ := by
  have hs := r₀.match23 j l
  refine ⟨hs,r₀.split24 j l,terminal x,r₀.separation,?_⟩
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have h := (jet_flat hp hq).mp hs
  have hh : Tendsto (fun u => (chart (inertiaAt M f) τ u -
      chart (inertiaAt N f') τ u)/u^24) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart (inertiaAt M f) τ u-chart (inertiaAt N f') τ u) 24)) :=
    jet_limit (n:=24) (hp.sub hq) (fun i hi => h i (by omega))
  rw [term_sub hp hq,delta24 j l] at hh
  rw [←cube_away τ,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,←pow_mul,chart] using hh

end Root

theorem Difference.leading (h : Difference side p q t) :
    ∀ᶠ s in 𝓝[≠] t, (1/10^9)*(s-t)^8 < |p s-q s| ∧
      |p s-q s| < (3/10^9)*(s-t)^8 := by
  obtain ⟨u,hu,hv⟩ := h.limit
  have hb : 1/10^9 < |u| ∧ |u| < 3/10^9 := by
    cases side <;> norm_num [lastFloor,reached] at hu ⊢
    all_goals
      rw [abs_lt,lt_abs]
      constructor
      · first | left; linarith | right; linarith
      constructor <;> linarith
  filter_upwards [hv.abs.eventually (Ioo_mem_nhds hb.1 hb.2),self_mem_nhdsWithin] with s hs ht
  have hpos : 0<(s-t)^8 := by
    rw [←(show Even 8 by decide).pow_abs]
    exact pow_pos (abs_pos.mpr (sub_ne_zero.mpr (show s≠t from ht))) _
  rw [abs_div,abs_of_pos hpos] at hs
  exact ⟨(lt_div_iff₀ hpos).mp hs.1,(div_lt_iff₀ hpos).mp hs.2⟩

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
