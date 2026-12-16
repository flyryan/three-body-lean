module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFrame

/-! # Contact row 15 with reflected energy -/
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

namespace Frame

set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def eq15 (d₀ : Frame) :=
  1050*d₀.sqU*d₀.m*d₀.p+2100*d₀.sqU*d₀.m*d₀.q+912*d₀.sqU*d₀.q+350*d₀.sqV*d₀.m*d₀.p-2100*d₀.sqV*d₀.m*d₀.q
    -912*d₀.sqV*d₀.q+1050*d₀.m*d₀.p+420*d₀.m*d₀.q-441*d₀.G*d₀.p+456*d₀.p

variable {d₀ : Frame} (j : d₀.Valid)
include j

set_option maxHeartbeats 9000000 in
lemma diff15 :
    (1470)*
      ((d₀.atSign 1).c15-(d₀.atSign (-1)).c15)=
    d₀.cusp*d₀.singleMass*d₀.A^1*d₀.eq15 := by
  have hu := j.une
  have hv := j.vne
  have ha := j.plus.ne'
  simp only [atSign,Data.c15,eq15,sqU,sqV,cusp,skew,mixing,
    tau,whole,singleMass]
  field_simp
  ring

theorem vanishes15 (he : (d₀.atSign 1).c15=(d₀.atSign (-1)).c15) :
    d₀.eq15=0 := by
  have he' := diff15 j
  rw [he,sub_self,mul_zero] at he'
  apply (mul_eq_zero.mp he'.symm).resolve_left
  exact mul_ne_zero (mul_ne_zero j.cusp_pos.ne' j.single.ne') (pow_ne_zero _ j.plus.ne')

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
