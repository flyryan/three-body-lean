module

public import ThreeBody.SpatialLiftDescribes

/-! # Geometry of a fixed-mass ambiguity -/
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

/-- Coordinates for a possible tie between opposite, nonzero inner
energies. Their dimensionless coefficients are A and -A. The cosines
are u+v and u-v. Variables m and K absorb the two mass fractions. -/
structure Frame where
  size : ℝ
  A : ℝ
  u : ℝ
  v : ℝ
  m : ℝ
  K : ℝ
  G : ℝ
  L : ℝ
  p : ℝ
  q : ℝ

namespace Frame
variable (d₀ : Frame)

def sqU := d₀.u^2
def sqV := d₀.v^2
def skew := d₀.m*d₀.A/d₀.v
def mixing := (d₀.K-d₀.m^2)*d₀.A^2/d₀.v^2
def tau := d₀.u*d₀.v/d₀.A^3
def singleMass := 5*d₀.A^3/(216*d₀.u*d₀.v)
def whole := d₀.G*d₀.singleMass
def cusp := d₀.size*d₀.G*d₀.mixing

/-- Evaluate at the signs +1 and -1. -/
def atSign (i : ℝ) : Data :=
  ⟨d₀.size,d₀.cusp,d₀.u+i*d₀.v,d₀.p,
   5/2*d₀.p*(d₀.u+i*d₀.v)+d₀.q*(d₀.u-i*d₀.v),
   d₀.L/d₀.tau-i*d₀.G*d₀.mixing*d₀.A,i*d₀.A,d₀.whole,d₀.singleMass,d₀.skew,d₀.mixing⟩

/-- Only necessary conditions on the data. -/
structure Valid : Prop where
  size : 0<d₀.size
  plus : 0<d₀.A
  mix : 0<d₀.u*d₀.v
  body : d₀.m^2<d₀.K
  total : 1<d₀.G
  motion : 0≤d₀.L
  angle : d₀.sqU+d₀.sqV≤1
  bound : 4*d₀.sqU*d₀.sqV≤(1-d₀.sqU-d₀.sqV)^2
  gravity : 2304*d₀.sqU*(4*d₀.K-3*d₀.m^2)^3=25*d₀.sqV^2*(d₀.G-1)^2

variable {d₀}
namespace Valid
variable (h₀ : d₀.Valid)
include h₀

lemma une : d₀.u≠0 := left_ne_zero_of_mul h₀.mix.ne'
lemma vne : d₀.v≠0 := right_ne_zero_of_mul h₀.mix.ne'
lemma apos : 0<d₀.sqU := sq_pos_of_ne_zero h₀.une
lemma bpos : 0<d₀.sqV := sq_pos_of_ne_zero h₀.vne
lemma tpos : 0<d₀.tau := div_pos h₀.mix (pow_pos h₀.plus 3)
lemma single : 0<d₀.singleMass := by
  rw [singleMass,mul_assoc]
  exact div_pos (mul_pos (by norm_num) (pow_pos h₀.plus 3)) (mul_pos (by norm_num) h₀.mix)

lemma cusp_pos : 0<d₀.cusp := by
  exact mul_pos (mul_pos h₀.size (lt_trans one_pos h₀.total))
    (div_pos (mul_pos (sub_pos.mpr h₀.body) (pow_pos h₀.plus 2)) h₀.bpos)

end Valid

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
