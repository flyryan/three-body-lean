module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterEvent

/-! # Reading off the first separation in ordinary time -/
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

namespace Event

variable {u v w : Event t}

lemma chain {k : ℕ} (h : Jet k u.size t v.size t)
    (l : Jet k u.size t w.size t) : Jet k v.size t w.size t := by
  rw [term_jet] at h l ⊢
  exact fun i hi => (h i hi).symm.trans (l i hi)

theorem split {k : ℕ} (h : u.row k < v.row k) : ¬Jet k u.size t v.size t := by
  intro e
  exact h.ne ((term_jet _ _ _ _ _).mp e k le_rfl)

/-- A difference of order eighteen in the collision chart is a difference
of order six in ordinary time, on both sides of the encounter. -/
lemma limit18 (h : Jet 17 u.size t v.size t) :
    Tendsto (fun s => (u.size s-v.size s)/(s-t)^6) (𝓝[≠] t)
      (𝓝 (u.row 18-v.row 18)) := by
  have hu := analytic_chart u.hit.maximal u.hit.ordinary (mem_univ t)
  have hv := analytic_chart v.hit.maximal v.hit.ordinary (mem_univ t)
  have h₁ := (jet_flat hu hv).mp h
  have hh : Tendsto (fun x => (chart u.size t x - chart v.size t x)/x^18) (𝓝[≠] 0)
      (𝓝 (term (fun x => chart u.size t x-chart v.size t x) 18)) :=
    jet_limit (n:=18) (hu.sub hv) (fun i hi => h₁ i (by omega))
  change AnalyticAt ℝ (chart u.size t) 0 at hu
  change AnalyticAt ℝ (chart v.size t) 0 at hv
  rw [term_sub hu hv] at hh
  rw [←cube_away t,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,←pow_mul,chart,row] using hh

lemma eventually_lt (h : Jet 17 u.size t v.size t) (hs : u.row 18 < v.row 18) :
    ∀ᶠ s in 𝓝[≠] t, u.size s < v.size s := by
  filter_upwards [(limit18 h).eventually (gt_mem_nhds (sub_neg.mpr hs)),
    self_mem_nhdsWithin] with s hneg ht
  have hp : 0 < (s-t)^6 :=
    Even.pow_pos (by decide : Even 6) (sub_ne_zero.mpr (show s≠t from ht))
  have := (div_lt_iff₀ hp).mp hneg
  simpa only [zero_mul,sub_neg] using this

end Event

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
