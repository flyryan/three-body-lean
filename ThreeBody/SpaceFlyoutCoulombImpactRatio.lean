module

public import ThreeBody.SpaceFlyoutCoulombImpactAmbiguity

/-! # A dimensionless strictly increasing mass ratio from two differing collisions -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
def ratio (x y : ℝ) := (1+y)^2 * (1+x*y/(1+x+y))

lemma ratio_left (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : a < b) :
    ratio a c < ratio b c := by
  have h₁ := mul_pos (sub_pos.mpr hh) (mul_pos hc (add_pos zero_lt_one hc))
  rw [ratio,ratio,mul_lt_mul_iff_right₀ (by positivity : 0 < (1+c)^2),
    add_lt_add_iff_left,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁]

lemma ratio_right (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : a < b) :
    ratio c a < ratio c b := by
  have h₁ := mul_pos (sub_pos.mpr hh) (mul_pos hc (add_pos zero_lt_one hc))
  have hk : c*a/(1+c+a) < c*b/(1+c+b) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁]
  have ht : (1+a)^2 < (1+b)^2 := by gcongr
  unfold ratio
  exact mul_lt_mul_of_pos_left (add_lt_add_right hk 1) (by positivity : 0 < (1+a)^2) |>.trans
    (mul_lt_mul_of_pos_right ht (by positivity))

lemma ratio_test (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : 0 < a₀) (hb' : 0 < c₀) (hc' : 0 < c₁)
    (h₁ : blend b c=blend c₀ c₁) (h₂ : blend a c=blend a₀ c₁)
    (hr : ratio (a/c) (b/c)=ratio (a₀/c₁) (c₀/c₁)) : c ≤ c₁ := by
  by_contra! hlt
  rw [blend_swap,blend_swap c₀ c₁] at h₁
  rw [blend_swap,blend_swap a₀ c₁] at h₂
  have ha₁ := reverse_order hc' hc ha' ha h₂.symm hlt
  have hb₁ := reverse_order hc' hc hb' hb h₁.symm hlt
  have h₃ : a/c < a₀/c₁ := by gcongr
  have h₄ : b/c < c₀/c₁ := by gcongr
  exact ((ratio_left (c:=b/c) (by positivity) (by positivity) (by positivity) h₃).trans
    (ratio_right (c:=a₀/c₁) (by positivity) (by positivity) (by positivity) h₄)).ne hr

lemma two_inverse (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : 0 < a₀) (hb' : 0 < c₀) (hc' : 0 < c₁)
    (h₁ : blend b c=blend c₀ c₁) (h₂ : blend a c=blend a₀ c₁)
    (hr : ratio (a/c) (b/c)=ratio (a₀/c₁) (c₀/c₁)) : a=a₀ ∧ b=c₀ ∧ c=c₁ := by
  have he := le_antisymm (ratio_test ha hb hc ha' hb' hc' h₁ h₂ hr)
    (ratio_test ha' hb' hc' ha hb hc h₁.symm h₂.symm hr.symm)
  subst c₁
  have aux : ∀ x y : ℝ, 0 < x → 0 < y → blend x c = blend y c → x=y := by
    intro x y hx hy h
    rcases lt_trichotomy x y with hl|hl|hl
    · exact False.elim ((blend_left hx hy hc hl).ne h)
    · exact hl
    exact False.elim ((blend_left hy hx hc hl).ne h.symm)
  exact ⟨aux _ _ ha ha' h₂,aux _ _ hb hb' h₁,rfl⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
