module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFrame

/-! # Contact row 16 with reflected energy -/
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

def eq16 (d₀ : Frame) :=
  -35654850*d₀.sqU^2*d₀.m^3+71309700*d₀.sqU^2*d₀.m*d₀.K+8489250*d₀.sqU^2*d₀.K
    -71309700*d₀.sqU*d₀.sqV*d₀.m^3+142619400*d₀.sqU*d₀.sqV*d₀.m*d₀.K+2835000*d₀.sqU*d₀.sqV*d₀.m
    +50935500*d₀.sqU*d₀.sqV*d₀.K+149925*d₀.sqU*d₀.sqV+23769900*d₀.sqU*d₀.m^3-3541230*d₀.sqU*d₀.m^2*d₀.G
    -47539800*d₀.sqU*d₀.m*d₀.K+3541230*d₀.sqU*d₀.K*d₀.G-7276500*d₀.sqU*d₀.K-7130970*d₀.sqV^2*d₀.m^3
    +14261940*d₀.sqV^2*d₀.m*d₀.K+945000*d₀.sqV^2*d₀.m+8489250*d₀.sqV^2*d₀.K+149925*d₀.sqV^2
    +7923300*d₀.sqV*d₀.m^3-3541230*d₀.sqV*d₀.m^2*d₀.G-15846600*d₀.sqV*d₀.m*d₀.K-567000*d₀.sqV*d₀.m
    +3541230*d₀.sqV*d₀.K*d₀.G-7276500*d₀.sqV*d₀.K+124355*d₀.sqV*d₀.G-7082460*d₀.sqV*d₀.L
    -3541230*d₀.sqV*d₀.p^2*d₀.tau-2832984*d₀.sqV*d₀.q^2*d₀.tau-22200*d₀.sqV-1697850*d₀.m^3
    +708246*d₀.m^2*d₀.G+3395700*d₀.m*d₀.K-708246*d₀.K*d₀.G+727650*d₀.K

variable {d₀ : Frame} (j : d₀.Valid)
include j

set_option maxHeartbeats 9000000 in
lemma diff16 :
    (5605600*d₀.v^2)*
      ((d₀.atSign 1).c16-(d₀.atSign (-1)).c16)=
    d₀.cusp*d₀.singleMass*d₀.A^3*d₀.eq16 := by
  have hu := j.une
  have hv := j.vne
  have ha := j.plus.ne'
  simp only [atSign,Data.c16,eq16,sqU,sqV,cusp,skew,mixing,
    tau,whole,singleMass]
  field_simp
  ring

theorem vanishes16 (he : (d₀.atSign 1).c16=(d₀.atSign (-1)).c16) :
    d₀.eq16=0 := by
  have he' := diff16 j
  rw [he,sub_self,mul_zero] at he'
  apply (mul_eq_zero.mp he'.symm).resolve_left
  exact mul_ne_zero (mul_ne_zero j.cusp_pos.ne' j.single.ne') (pow_ne_zero _ j.plus.ne')

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
