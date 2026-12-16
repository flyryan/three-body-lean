module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeData

/-! # A coefficient comparison with a known mass triple -/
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
variable {x : Point 9} {R₀ : ℝ}

lemma exact_batch {i : Data} (m : Input ℝ) (hm : m=input i)
    (j : Launch i M R₀ ℓ τ Q V D f) {k : ℕ} (hn : n≤k) :
    batch m k n=term (chart (inertiaAt M f) τ) n := by
  rw [hm]
  exact Program.physical j.run.sight j.units.cube j.run.maximal j.run.ordinary j.state hn

namespace Root
variable (r₀ : Root x)
include r₀

lemma high (ha : 10≤n) (hb : n≤18) (hn : n≠11) :
    batch (lead x) 18 n=batch (follow x) 18 n := by
  let k : Fin 9 := ⟨if n=10 then 1 else n-10,by split <;> omega⟩
  have hk : k.val=if n=10 then 1 else n-10 := rfl
  have hs : index k=n := by unfold index; split_ifs at hk ⊢ <;> omega
  have e₀ := r₀.exact_eq k
  rw [system,ite_eq_right (show k≠0 by split_ifs at hk <;> omega),hs] at e₀
  exact sub_eq_zero.mp e₀

theorem match18 (j : Launch (one x) M R₀ ℓ τ Q V D f)
    (l : Launch (two x) M R₀ ℓ τ Q' V' D' f') :
    Jet 18 (inertiaAt M f) τ (inertiaAt M f') τ := by
  rw [term_jet]
  intro n hn
  by_cases h : n<10
  · rw [j.coefficient (by omega),l.coefficient (by omega),low_eq x h]
  by_cases ho : n=11
  · subst n
    rw [j.coefficient (by decide),l.coefficient (by decide),eleven]
  rw [←exact_batch _ (lead_input x) j hn,←exact_batch _ (follow_input x) l hn]
  exact r₀.high (by omega) hn ho

omit r₀ in
theorem delta19 (j : Launch (one x) M R₀ ℓ τ Q V D f)
    (l : Launch (two x) M R₀ ℓ τ Q' V' D' f') :
    term (chart (inertiaAt M f) τ) 19-term (chart (inertiaAt M f') τ) 19=terminal x := by
  rw [←exact_batch _ (lead_input x) j (le_refl 19),
    ←exact_batch _ (follow_input x) l (le_refl 19)]
  rfl

theorem split19 (j : Launch (one x) M R₀ ℓ τ Q V D f)
    (l : Launch (two x) M R₀ ℓ τ Q' V' D' f') :
    ¬Jet 19 (inertiaAt M f) τ (inertiaAt M f') τ := by
  intro k
  have h := (term_jet _ _ _ _ _).mp k 19 le_rfl
  have hp := delta19 j l
  rw [h,sub_self] at hp
  have hs := r₀.separation
  rw [←hp] at hs
  norm_num [lastFloor,reached] at hs

end Root

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
