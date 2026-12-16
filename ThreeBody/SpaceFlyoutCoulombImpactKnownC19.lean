module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFrame

/-! # The remaining odd row on the reflected branch -/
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

def eq19 (d₀ : Frame) :=
  -299500740*d₀.sqU^2*d₀.m^3*d₀.p-599001480*d₀.sqU^2*d₀.m^3*d₀.q+599001480*d₀.sqU^2*d₀.m*d₀.K*d₀.p
    +1198002960*d₀.sqU^2*d₀.m*d₀.K*d₀.q+46243260*d₀.sqU^2*d₀.K*d₀.p+184973040*d₀.sqU^2*d₀.K*d₀.q
    -599001480*d₀.sqU*d₀.sqV*d₀.m^3*d₀.p+399334320*d₀.sqU*d₀.sqV*d₀.m^3*d₀.q
    +1198002960*d₀.sqU*d₀.sqV*d₀.m*d₀.K*d₀.p-798668640*d₀.sqU*d₀.sqV*d₀.m*d₀.K*d₀.q
    +8215200*d₀.sqU*d₀.sqV*d₀.m*d₀.p+16430400*d₀.sqU*d₀.sqV*d₀.m*d₀.q+277459560*d₀.sqU*d₀.sqV*d₀.K*d₀.p
    +484984*d₀.sqU*d₀.sqV*d₀.q-199667160*d₀.sqU*d₀.m^3*d₀.p+133111440*d₀.sqU*d₀.m^3*d₀.q
    +39050550*d₀.sqU*d₀.m^2*d₀.G*d₀.p-39050550*d₀.sqU*d₀.m^2*d₀.G*d₀.q+399334320*d₀.sqU*d₀.m*d₀.K*d₀.p
    -266222880*d₀.sqU*d₀.m*d₀.K*d₀.q-39050550*d₀.sqU*d₀.K*d₀.G*d₀.p+39050550*d₀.sqU*d₀.K*d₀.G*d₀.q
    +79274160*d₀.sqU*d₀.K*d₀.p-79274160*d₀.sqU*d₀.K*d₀.q-59900148*d₀.sqV^2*d₀.m^3*d₀.p
    +199667160*d₀.sqV^2*d₀.m^3*d₀.q+119800296*d₀.sqV^2*d₀.m*d₀.K*d₀.p-399334320*d₀.sqV^2*d₀.m*d₀.K*d₀.q
    +2738400*d₀.sqV^2*d₀.m*d₀.p-16430400*d₀.sqV^2*d₀.m*d₀.q+46243260*d₀.sqV^2*d₀.K*d₀.p
    -184973040*d₀.sqV^2*d₀.K*d₀.q-484984*d₀.sqV^2*d₀.q-66555720*d₀.sqV*d₀.m^3*d₀.p
    -133111440*d₀.sqV*d₀.m^3*d₀.q+39050550*d₀.sqV*d₀.m^2*d₀.G*d₀.p+39050550*d₀.sqV*d₀.m^2*d₀.G*d₀.q
    +133111440*d₀.sqV*d₀.m*d₀.K*d₀.p+266222880*d₀.sqV*d₀.m*d₀.K*d₀.q+8215200*d₀.sqV*d₀.m*d₀.p
    +3286080*d₀.sqV*d₀.m*d₀.q-39050550*d₀.sqV*d₀.K*d₀.G*d₀.p-39050550*d₀.sqV*d₀.K*d₀.G*d₀.q
    +79274160*d₀.sqV*d₀.K*d₀.p+79274160*d₀.sqV*d₀.K*d₀.q-968044*d₀.sqV*d₀.G*d₀.p+78101100*d₀.sqV*d₀.L*d₀.p
    +58575825*d₀.sqV*d₀.p^3*d₀.tau+78101100*d₀.sqV*d₀.p*d₀.q^2*d₀.tau-96000*d₀.sqV*d₀.p
    +42785820*d₀.m^3*d₀.p+9507960*d₀.m^3*d₀.q-19525275*d₀.m^2*d₀.G*d₀.p-85571640*d₀.m*d₀.K*d₀.p
    -19015920*d₀.m*d₀.K*d₀.q+19525275*d₀.K*d₀.G*d₀.p-19818540*d₀.K*d₀.p

variable {d₀ : Frame} (j : d₀.Valid)
include j

set_option maxHeartbeats 9000000 in
lemma diff19 :
    (44732688*d₀.v^2)*
      ((d₀.atSign 1).c19-(d₀.atSign (-1)).c19)=
    d₀.cusp*d₀.singleMass*d₀.A^3*d₀.eq19 := by
  have hu := j.une
  have hv := j.vne
  have ha := j.plus.ne'
  simp only [atSign,Data.c19,eq19,sqU,sqV,cusp,skew,mixing,
    tau,whole,singleMass]
  field_simp
  ring

theorem vanishes19 (he : (d₀.atSign 1).c19=(d₀.atSign (-1)).c19) :
    d₀.eq19=0 := by
  have he' := diff19 j
  rw [he,sub_self,mul_zero] at he'
  apply (mul_eq_zero.mp he'.symm).resolve_left
  exact mul_ne_zero (mul_ne_zero j.cusp_pos.ne' j.single.ne') (pow_ne_zero _ j.plus.ne')

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
