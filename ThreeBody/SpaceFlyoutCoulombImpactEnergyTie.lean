module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyProduce

/-! # Opposite energies with matching scalar records through eleven or thirteen -/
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
namespace PairEnergy
open Fork (Actual)
variable {I Λ v' g₀ : ℝ} {J₁ J₂ : Coeff}

theorem lower
    (j : Readout J₁ I Λ b 0 0 v a g₀ h 0 r)
    (k : Readout J₂ I Λ 0 0 0 v' (-a) g₀ h 0 r)
    (hv : I*(v'-v)=2*Λ*a) (ha : 5*a^3=54*h*b^2) :
    ∀ n≤11, J₁ n=J₂ n := by
  intro n hn
  interval_cases n
  · rw [j.row0,k.row0]
  · rw [j.row1,k.row1]
  · rw [j.row2,k.row2]
  · rw [j.row3,k.row3]
  · rw [j.row4,k.row4]
  · rw [j.row5,k.row5]
  · rw [j.row6,k.row6]
    linarith only [hv]
  · rw [j.row7,k.row7]
  · rw [j.row8,k.row8,neg_sq]
  · rw [j.row9,k.row9]
  · rw [j.row10,k.row10,second,second]
    congr 1
    linarith only [ha]
  · rw [j.row11,k.row11]

lemma last
    (j : Readout J₁ I Λ b 0 0 v a g₀ h 0 r)
    (k : Readout J₂ I Λ 0 0 0 v' (-a) g₀ h 0 r)
    (hv : I*(v'-v)=2*Λ*a) (ha : 5*a^3=54*h*b^2)
    (hc : 11*g₀+18*h*b^2=12*h) :
    ∀ n≤13, J₁ n=J₂ n := by
  intro n hn
  by_cases h₁ : n≤11
  · exact lower j k hv ha n h₁
  rcases (by omega : n=12 ∨ n=13) with rfl|rfl
  · rw [j.row12,k.row12]
    unfold second third
    linear_combination (g₀/12)*hv + (Λ*a/66)*hc
  simp [j.row13,k.row13]

lemma shifted (M : Masses) (ℓ a v : ℝ) :
    outerMass M*(v+2*(innerMass M*ℓ^2)*a/outerMass M-v)=2*(innerMass M*ℓ^2)*a := by
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (outer_pos M).ne']

lemma difference (hv : I*(v'-v)=2*Λ*a) :
    Λ*(5*a/9)+I*(v/2-g₀) - (Λ*(5*(-a)/9)+I*(v'/2-g₀))=Λ*a/9 := by
  linarith only [hv]

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
