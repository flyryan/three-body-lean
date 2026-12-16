module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownRanges
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownDifference
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownProof

/-! # Same masses and different energies through order nineteen -/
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

namespace Known

open Lift
open Shooting.Inclined (total)
variable {x : Point 6} {R₀ : ℝ}

/-- The same ordered mass triple, the same gravity, the same contact
date and pair. Both launches are global, have negative energy, and have
positive angular momentum magnitude. -/
structure Witness (M : Masses) (Q V Q' V' : Triple3)
    (f f' : ℝ → Triple3) (t : ℝ) : Prop where
  first : Realization M Q V f t
  second : Realization M Q' V' f' t
  lower : -9 < M.energyOf Q' V'
  upper : M.energyOf Q V < -8
  margin : 43/1000 < M.energyOf Q V-M.energyOf Q' V' ∧
    M.energyOf Q V-M.energyOf Q' V' < 44/1000
  spin : 0 < ‖total M Q V‖^2 ∧ ‖total M Q V‖^2 < ‖total M Q' V'‖^2
  series : Difference (inertiaAt M f) (inertiaAt M f') t

lemma Witness.energy_ne (a₀ : Witness M Q V Q' V' f f' t) :
    M.energyOf Q V≠M.energyOf Q' V' := by linarith only [a₀.margin]

lemma same_scale (j : ScaleFor (one x) M R₀ ℓ) :
    ScaleFor (two x) M R₀ ℓ :=
  ⟨j.far,j.close,j.weight,j.cusp,j.full,j.single,j.cube,j.shift,j.mix⟩

namespace Root
variable (r₀ : Root x)
include r₀

theorem witness (j : Launch (one x) M R₀ ℓ t Q V D f)
    (l : Launch (two x) M R₀ ℓ t Q' V' D' f') :
    Witness M Q V Q' V' f f' t := by
  obtain ⟨_,h₁,h₄,h₅⟩ := r₀.signs
  have hu : 0<2*x 1*x 5 := by positivity
  have hd := j.global (by simpa [one,datum] using h₄)
  have hd' := l.global (by simpa [two,datum] using add_pos h₄ hu)
  subst D D'
  refine ⟨realization j rfl rfl,realization l rfl rfl,?_,?_,?_,?_,r₀.difference j l⟩
  · rw [l.run.total]
    exact r₀.energies.1
  · rw [j.run.total]
    exact r₀.energies.2.1
  · rw [j.run.total,l.run.total]
    exact r₀.energies.2.2
  rw [j.vector,l.vector,j.allowed.angular_sq,l.allowed.angular_sq]
  simpa [Lift.spin,one,two,datum] using And.intro h₄ hu

theorem provide {G : ℝ} (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Ratios M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness M Q V Q' V' f f' t := by
  obtain ⟨M,R,_,he,u₀,h₀⟩ := r₀.allowed.1.provide hG
  refine ⟨M,he,r₀.ratios u₀,?_⟩
  have hx : 0 < ‖point R‖ := by rw [Lift.length u₀.far]; exact u₀.far
  have hh := Fork.actual M (Lift.energy (two x)) hx (Lift.velocity (two x) R) r₀.allowed.2.unit
  filter_upwards [h₀,hh] with t ht ht'
  obtain ⟨_,_,_,_,j⟩ := ht
  obtain ⟨Q,V,D,f,k⟩ := ht'
  exact ⟨_,_,Q,V,_,f,r₀.witness j ⟨r₀.allowed.2,same_scale u₀,k⟩⟩

end Root

/-- With the energy and angular momentum withheld, order nineteen
need not determine even the energy at fixed masses and gravity. -/
theorem nineteen (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Ratios M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness M Q V Q' V' f f' t := by
  obtain ⟨_,h⟩ := exists_root
  exact h.provide hG

end Known

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
