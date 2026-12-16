module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchFamily

/-! # A common punctured neighborhood free of measurement ties -/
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

namespace Batch

variable {u v : Event t}

/-- Every first difference of even order has the same leading coefficient
on the two sides in ordinary time. -/
theorem ordinary_limit (hs : Jet n u.size t v.size t) (he : Even (n+1)) :
    Tendsto (fun s => (u.size s-v.size s)/|s-t|^(((n+1:ℕ):ℝ)/3)) (𝓝[≠] t)
      (𝓝 (u.row (n+1)-v.row (n+1))) := by
  have hu := analytic_chart u.hit.maximal u.hit.ordinary (mem_univ t)
  have hv := analytic_chart v.hit.maximal v.hit.ordinary (mem_univ t)
  have h := (jet_flat hu hv).mp hs
  have hh : Tendsto (fun x => (chart u.size t x - chart v.size t x)/x^(n+1)) (𝓝[≠] 0)
      (𝓝 (term (fun x => chart u.size t x-chart v.size t x) (n+1))) :=
    jet_limit (n:=n+1) (hu.sub hv) (fun i hi => h i (by omega))
  change AnalyticAt ℝ (chart u.size t) 0 at hu
  change AnalyticAt ℝ (chart v.size t) 0 at hv
  rw [term_sub hu hv] at hh
  rw [←cube_away t,tendsto_map'_iff]
  have e (x : ℝ) : |x^3|^(((n+1:ℕ):ℝ)/3)=x^(n+1) := by
    rw [abs_pow,←Real.rpow_natCast_mul (abs_nonneg x),
      show ((3:ℕ):ℝ)*(((n+1:ℕ):ℝ)/3)=((n+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast,he.pow_abs]
  simpa only [Function.comp_def,add_sub_cancel_left,e,chart,Event.row] using hh

theorem eventually_distinct (hs : Jet n u.size t v.size t) (he : Even (n+1))
    (d : Separate (n+1) u v) :
    ∀ᶠ s in 𝓝[≠] t, u.size s ≠ v.size s := by
  filter_upwards [(ordinary_limit hs he).eventually_ne (sub_ne_zero.mpr d.term)] with s h
  intro heq
  exact h (by simp [heq])

/-- A single punctured neighborhood suffices for all pairs of branches. -/
theorem finite_neighborhood {k : ℕ} {z : Fin k → Event t}
    (hs : ∀ i j, Jet n (z i).size t (z j).size t) (he : Even (n+1))
    (hd : ∀ i j, i≠j → Separate (n+1) (z i) (z j)) :
    ∀ᶠ s in 𝓝[≠] t, Function.Injective (fun i => (z i).size s) := by
  have all : ∀ᶠ s in 𝓝[≠] t, ∀ i j, (z i).size s=(z j).size s → i=j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i=j
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [eventually_distinct (hs i j) he (hd i j h)] with s hgap
    exact fun h => False.elim (hgap h)
  exact all.mono fun _ h _ _ => h _ _

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
