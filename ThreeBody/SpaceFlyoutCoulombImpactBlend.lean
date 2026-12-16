module

public import ThreeBody.SpaceFlyoutCoulombImpactTriple

/-! # The three pair coefficients determine the three masses in fixed gravitational units -/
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
/-- The part of the singular coefficient depending on the two colliding masses. -/
def blend (a b : ℝ) := (a*b)^3 / (a+b)

lemma blend_swap (a b : ℝ) : blend a b=blend b a := by
  rw [blend,blend,mul_comm,add_comm]

lemma blend_left (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a < b) :
    blend a c < blend b c := by
  rw [blend,blend,div_lt_div_iff₀ (by positivity) (by positivity)]
  have hs : 0 < (b-a)*(c^3*(a*b*(a+b)+c*(a^2+a*b+b^2))) :=
    mul_pos (by linarith) (by positivity)
  linarith only [hs]

lemma reverse_order (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < r)
    (he : blend a c = blend b r) (h : a < b) : r < c := by
  by_contra! h'
  have hj : blend b c ≤ blend b r := by
    rcases h'.eq_or_lt with h₁|h₁
    · rw [h₁]
    rw [blend_swap,blend_swap b r]
    exact (blend_left hc hd hb h₁).le
  exact (blend_left ha hb hc h).not_ge (he ▸ hj)

lemma first_unique (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : 0 < a₀) (hb' : 0 < c₀) (hc' : 0 < c₁)
    (h₁ : blend b c=blend c₀ c₁) (h₂ : blend a c=blend a₀ c₁)
    (h₃ : blend a b=blend a₀ c₀) : a ≤ a₀ := by
  by_contra! he
  have hb₁ := reverse_order ha' ha hb' hb h₃.symm he
  have hc₁ := reverse_order ha' ha hc' hc h₂.symm he
  apply (blend_left hb hb' hc hb₁).not_ge
  rw [h₁,blend_swap,blend_swap c₀ c₁]
  exact (blend_left hc hc' hb' hc₁).le

lemma triple_unique (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : 0 < a₀) (hb' : 0 < c₀) (hc' : 0 < c₁)
    (h₁ : blend b c=blend c₀ c₁) (h₂ : blend a c=blend a₀ c₁)
    (h₃ : blend a b=blend a₀ c₀) : a=a₀ ∧ b=c₀ ∧ c=c₁ := by
  have he : a=a₀ := le_antisymm (first_unique ha hb hc ha' hb' hc' h₁ h₂ h₃)
    (first_unique ha' hb' hc' ha hb hc h₁.symm h₂.symm h₃.symm)
  subst a₀
  have aux : ∀ x y : ℝ, 0 < x → 0 < y → blend a x = blend a y → x=y := by
    intro x y hx hy h
    rw [blend_swap,blend_swap a y] at h
    rcases lt_trichotomy x y with hl|hl|hl
    · exact False.elim ((blend_left hx hy ha hl).ne h)
    · exact hl
    exact False.elim ((blend_left hy hx ha hl).ne h.symm)
  exact ⟨rfl,aux _ _ hb hb' h₃,aux _ _ hc hc' h₂⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
