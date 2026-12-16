module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioPossible

/-! # Three distinct unordered mass spectra -/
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

/-- The fraction accounted for by the heaviest body. -/
noncomputable def largest (M : Masses) : ℝ := max M.m₁ (max M.m₂ M.m₃)/M.total

namespace Trio
open Lift
variable {keep : Bool} {x : Point 15} {R₀ : ℝ}

namespace Root
variable (j : Root keep x)
include j

lemma large_a (u : ScaleFor (one x) M R₀ ℓ) :
    59/100 < largest M ∧ largest M < 62/100 := by
  have h := j.bounds
  have hg := j.forces
  have ha := Free.share_bounds u (u:=36/100) (v:=382/1000)
    (by change 0 < ga x; linarith only [hg])
    (by change 36/100 * ga x < x 0; linarith only [h.b0,hg])
    (by change x 0 < 382/1000 * ga x; linarith only [h.b0,hg])
  have hw := Free.contrast_first u j.balances.2.2.2.1
  change x 4*(M.m₂+M.m₃)=M.m₂-M.m₃ at hw
  have hp := add_pos M.h₂ M.h₃
  have h₁ := mul_lt_mul_of_pos_right h.b4.1 hp
  have h₂ := mul_lt_mul_of_pos_right h.b4.2 hp
  have ht : M.total=M.m₁+M.m₂+M.m₃ := rfl
  unfold largest
  rw [lt_div_iff₀ M.total_pos,div_lt_iff₀ M.total_pos,max_lt_iff,max_lt_iff]
  refine ⟨lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_max_right _ _)),?_,?_,?_⟩ <;>
    linarith only [ha,hw,ht,h₁,h₂,M.total_pos]

lemma large_b (u : ScaleFor (two x) M R₀ ℓ) : 7/10 < largest M := by
  have h := j.bounds.b1
  have hg := j.forces
  have ha := Free.share_bounds u (u:=7/10) (v:=1)
    (by change 0 < ga x; linarith only [hg])
    (by change 7/10 * ga x < x 1; linarith only [h,hg])
    (by change x 1 < 1 * ga x; linarith only [h,hg])
  exact (lt_div_iff₀ M.total_pos).mpr (lt_of_lt_of_le ha.1 (le_max_left _ _))

lemma large_c (u : ScaleFor (three keep x) M R₀ ℓ) : largest M < 59/100 := by
  have h := j.bounds.b11
  have hg := j.forces
  have ha := Free.share_bounds u (u:=41/100) (v:=57/100)
    (by change 0 < gc keep x; linarith only [hg])
    (by change 41/100 * gc keep x < x 11; linarith only [h,hg])
    (by change x 11 < 57/100 * gc keep x; linarith only [h,hg])
  have ht : M.total=M.m₁+M.m₂+M.m₃ := rfl
  unfold largest
  rw [div_lt_iff₀ M.total_pos,max_lt_iff,max_lt_iff]
  exact ⟨by linarith only [ha,M.total_pos],by linarith only [ha,ht,M.h₃],
    by linarith only [ha,ht,M.h₂]⟩

end Root
end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
