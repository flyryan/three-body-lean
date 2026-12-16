module

public import ThreeBody.SpaceFlyoutCoulombImpactReachShift

/-! # Legendre terms of the outer potential and its rate along the outer velocity -/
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
namespace Multipole
/-- Homogeneous numerators. The two arguments are the projection Z and the squared radius S. -/
def L2 (z S : ℝ) := (3*z^2-S)/2
def L3 (z S : ℝ) := (5*z^3-3*S*z)/2
def L4 (z S : ℝ) := (35*z^4-30*S*z^2+3*S^2)/8
def L5 (z S : ℝ) := (63*z^5-70*S*z^3+15*S^2*z)/8

def V2 (z S n h : ℝ) := (3*z*n-h)*S-5*L2 z S*h
def V3 (z S n h : ℝ) := ((15*z^2-3*S)*n/2-3*z*h)*S-7*L3 z S*h

def A0 (M : Masses) := M.G*M.m₁*(M.m₂+M.m₃)
def A2 (M : Masses) := M.G*M.m₁*innerMass M
def A3 (M : Masses) := A2 M * (left M-right M)
def A4 (M : Masses) := A2 M * (left M^3+right M^3)
def A5 (M : Masses) := A3 M * (left M^2+right M^2)

def C0 (M : Masses) (f : ℝ → Triple3) (t : ℝ) := A0 M/reach M f t
def C2 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  A2 M*(L2 (aim M f t) (reach M f t^2)/reach M f t^5)
def C3 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  A3 M*(L3 (aim M f t) (reach M f t^2)/reach M f t^7)
def C4 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  A4 M*(L4 (aim M f t) (reach M f t^2)/reach M f t^9)
def C5 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  A5 M*(L5 (aim M f t) (reach M f t^2)/reach M f t^11)

def P0 (M : Masses) (f : ℝ → Triple3) (t : ℝ) := -A0 M*(swell M f t/reach M f t^3)
def P2 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  A2 M*(V2 (aim M f t) (reach M f t^2) (along M f t) (swell M f t)/reach M f t^7)
def P3 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  A3 M*(V3 (aim M f t) (reach M f t^2) (along M f t) (swell M f t)/reach M f t^9)

lemma a2_pos (M : Masses) : 0 < A2 M := mul_pos (mul_pos M.grav M.h₁) (inner_pos M)

lemma a3_nz (hm : M.m₂ ≠ M.m₃) : A3 M ≠ 0 := by
  have h : left M ≠ right M :=
    fun h' => hm ((div_left_inj₀ (add_pos M.h₂ M.h₃).ne').mp h')
  exact mul_ne_zero (a2_pos M).ne' (sub_ne_zero.mpr h)

lemma a5_nz (hm : M.m₂ ≠ M.m₃) : A5 M ≠ 0 :=
  mul_ne_zero (a3_nz hm) (add_pos (sq_pos_of_pos (Flyout.left_pos M))
    (sq_pos_of_pos (Flyout.right_pos M))).ne'

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
