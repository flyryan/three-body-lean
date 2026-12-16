module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltSeed

/-! # Exact agreement through nineteen and a positive twentieth discrepancy -/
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
namespace Tilted
/-- This positive discrepancy is the coefficient of |t−τ|^(20/3)
in the order of subtraction specified below. -/
def gap :=
  42355815391762056783123401*h₀/153898351042415475618257587200+
  4179996561451858810547075851/12465766434435653525078864563200

lemma gap_bounds : 34263/100000000 < gap ∧ gap < 34264/100000000 := by
  unfold gap
  constructor <;> linarith only [h_bounds.1,h_bounds.2]

lemma delta20 : one.c20-two.c20=gap := by
  rw [one,two,order20 _ _ _ _ _ _ angle]
  unfold gap V₀ a₂ g₀ Λ
  linear_combination (-(68771219393808717229926383616*h₀^3-
      21403142480704124367040739328*h₀^2-6196856750378700625323701136*h₀+
      4179996561451858810547075851)/1134384745533644470782176675251200)*equation

lemma agree16 : one.c16=two.c16 := by
  apply sub_eq_zero.mp
  rw [one,two,order16 _ _ _ _ _ _ angle,cancel16,mul_zero,zero_div]

lemma agree18 : one.c18=two.c18 := by
  apply sub_eq_zero.mp
  rw [one,two,order18 _ _ _ _ _ _ angle,cancel18,mul_zero,zero_div]

lemma agree15 : one.c15=two.c15 := by
  simp [one,two,slender,wide,Data.c15]

lemma agree17 : one.c17=two.c17 := by
  simp [one,two,slender,wide,Data.c17,response,shift₂,shift₃,shift₄]

lemma agree19 : one.c19=two.c19 := by
  simp [one,two,slender,wide,Data.c19]

theorem agreement (hn : n≤19) : one.coefficient n=two.coefficient n := by
  interval_cases n <;> rw [Data.coefficient,Data.coefficient]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact order10 _ _ _ _ _ _ angle
  · rfl
  · exact order12 _ _ _ _ _ _ angle
  · simp [one,two,slender,wide,Data.c13]
  · exact order14 _ _ _ _ _ _ angle
  · exact agree15
  · exact agree16
  · exact agree17
  · exact agree18
  · exact agree19

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
