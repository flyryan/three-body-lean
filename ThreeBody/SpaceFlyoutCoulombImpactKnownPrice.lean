module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFilters

/-! # Rational feasibility constraints at a root of the mass polynomial. -/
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

namespace Locator
open Narrow

/-- The product of the average velocity variable and quotient.
The load is the square of the corresponding energy displacement. -/
def pace (k r t : ℝ) :=
  P3 (meanSq k r t) (quotient k r t) t (k*t) / 7082460

def loadSq (k r t : ℝ) :=
  (1+r/11)^2*(k*t-t)^2 * meanSq k r t * t * quotient k r t

/-- The first six tests are kinematic. The last two say that the
smaller of the two candidate squared velocities can be nonnegative. -/
structure Room (k r t : ℝ) : Prop where
  time : 0<t
  early : t<1/16
  center : 0<meanSq k r t
  spread : 0<quotient k r t
  narrow : meanSq k r t + diffSq k r t < 1/36
  equation : scaleError k r t = 0
  motion : 0≤pace k r t
  capacity : loadSq k r t ≤ pace k r t ^ 2

variable {k : ℝ}

lemma parts (h : det k t≠0) :
    Frame.pressure (meanSq k r t) (diffSq k r t) (-t)=r ∧
    Frame.balance (meanSq k r t) (diffSq k r t) (-t) (k*t^2)=0 := by
  unfold Frame.pressure Frame.balance meanSq diffSq
  constructor <;> field_simp <;> unfold large small det <;> ring

lemma speed_price (a b k t : ℝ) :
    Frame.speed a (t*b) (-t) (k*t^2)=t*P3 a b t (k*t) := by
  unfold Frame.speed Narrow.P3
  ring

lemma cost (h : t≠0) (hb : quotient k r t≠0) :
    Frame.speed (meanSq k r t) (diffSq k r t) (-t) (k*t^2)/(7082460*diffSq k r t)
      * quotient k r t = pace k r t := by
  rw [square,speed_price,pace]
  field_simp

lemma conversion (h : scaleError k r t = 0) :
    2304*meanSq k r t * (4*(k*t^2)-3*(-t)^2)^3 =
    25*diffSq k r t^2*((1+r/11)-1)^2 := by
  rw [square]
  unfold scaleError at h
  linear_combination (t^2/121)*h

lemma weight_formula (M : Masses) : weight M=1+offset M/11 := by
  unfold offset
  ring

lemma heavy (M : Masses) : 1<weight M := by
  have h := offset_pos M
  rw [weight_formula]
  linarith only [h]

lemma bent (M : Masses) : 1<curvature M ↔ contrast M≠0 := by
  unfold curvature
  constructor
  · intro h hc
    simp [hc] at h
  intro hc
  exact lt_add_of_pos_right _ (div_pos (mul_pos (Flyout.left_pos M) (Flyout.right_pos M))
    (sq_pos_of_ne_zero hc))

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
