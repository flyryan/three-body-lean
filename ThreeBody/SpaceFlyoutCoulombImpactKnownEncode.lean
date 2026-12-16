module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMatch

/-! # Recovering the common scale and both velocities -/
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

def meanZ (i j : Data) := (i.z+j.z)/2
def halfZ (i j : Data) := (i.z-j.z)/2
def hidden (i j : Data) := (i.z*j.y-j.z*i.y)/(i.z^2-j.z^2)

/-- Coordinates for the reflected branch. Changing the orientation of
either velocity plane requires no sign convention on the velocity. -/
def encode (i j : Data) : Frame :=
  ⟨i.I,i.a,meanZ i j,halfZ i j,i.w*halfZ i j/i.a,
    (i.w^2+i.r)*(halfZ i j)^2/i.a^2,i.g/i.h,
    (i.V+j.V)/2*(meanZ i j*halfZ i j/i.a^3),i.p,hidden i j⟩

namespace Reflected
variable {i j : Data} (z₀ : Reflected i j)
include z₀

lemma product : 0<meanZ i j*halfZ i j := by
  unfold meanZ halfZ
  linarith only [z₀.direction]

lemma une : meanZ i j ≠ 0 := left_ne_zero_of_mul z₀.product.ne'
lemma vne : halfZ i j ≠ 0 := right_ne_zero_of_mul z₀.product.ne'

lemma third : (encode i j).singleMass=i.h := by
  change 5*i.a^3/(216*meanZ i j*halfZ i j)=i.h
  have h₀ := z₀.une
  have h₁ := z₀.vne
  apply (div_eq_iff (by positivity)).2
  unfold meanZ halfZ
  linear_combination -54*z₀.gap

lemma mixed : (encode i j).mixing=i.r := by
  change ((i.w^2+i.r)*(halfZ i j)^2/i.a^2-(i.w*halfZ i j/i.a)^2)*i.a^2/(halfZ i j)^2=i.r
  have h₀ := z₀.vne
  have h₁ := z₀.sign
  field_simp
  ring

lemma balanced : (encode i j).cusp=i.Λ := by
  rw [Frame.cusp,z₀.mixed]
  change i.I*(i.g/i.h)*i.r=i.Λ
  have hp := z₀.first.single
  field_simp
  linear_combination z₀.first.balance

lemma total : (encode i j).whole=i.g := by
  rw [Frame.whole,z₀.third]
  exact div_mul_cancel₀ _ z₀.first.single.ne'

lemma speed_plus : (encode i j).L/(encode i j).tau-(encode i j).G*
    (encode i j).mixing*(encode i j).A=i.V := by
  have h : (encode i j).tau≠0 :=
    (div_pos z₀.product (pow_pos z₀.sign 3)).ne'
  have hm : (encode i j).L=(i.V+j.V)/2*(encode i j).tau := rfl
  rw [hm,mul_div_cancel_right₀ _ h]
  apply mul_left_cancel₀ z₀.first.size.ne'
  rw [mul_sub,← mul_assoc i.I,←mul_assoc i.I]
  change i.I*((i.V+j.V)/2)-(encode i j).cusp*i.a=i.I*i.V
  rw [z₀.balanced]
  linear_combination z₀.average/2

lemma speed_minus : (encode i j).L/(encode i j).tau+(encode i j).G*
    (encode i j).mixing*(encode i j).A=j.V := by
  have h : (encode i j).tau≠0 :=
    (div_pos z₀.product (pow_pos z₀.sign 3)).ne'
  have hm : (encode i j).L=(i.V+j.V)/2*(encode i j).tau := rfl
  have hh := z₀.speed_plus
  rw [hm,mul_div_cancel_right₀ _ h] at hh ⊢
  linarith only [hh]

lemma first_y : 5/2*i.p*i.z+hidden i j*j.z=i.y := by
  have hd := z₀.direction
  unfold hidden
  field_simp
  linear_combination -2*i.z*z₀.off_diagonal

lemma second_y : 5/2*i.p*j.z+hidden i j*i.z=j.y := by
  have hd := z₀.direction
  unfold hidden
  field_simp
  linear_combination -2*j.z*z₀.off_diagonal

end Reflected

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
