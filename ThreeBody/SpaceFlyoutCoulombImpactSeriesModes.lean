module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesInterpolate

/-! # Force expressions in terms of two mass combinations -/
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
namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l
lemma low_step (n : ℕ) :
    v₀.low m n=correction v₀.a v₀.p n/n+offset 6 (fun i =>
      -9*m.pressure*(v₀.mean m i-m.shift*v₀.drift m i)) n := by
  simp only [Rows.low,offset,Constants.pressure]
  split
  · rw [l.cross_eq]
    ring
  · rfl

lemma tilt_step (n : ℕ) :
    v₀.tiltF m n=offset 4 (fun i => -9*m.pressure*v₀.drift m i) n := by
  simp only [Rows.tiltF,offset,Constants.pressure,Rows.drift]
  split
  · field_simp [l.nz]
    ring
  · rfl

lemma recoil_step (n : ℕ) :
    v₀.recoilF m n=offset 8 (fun i => -9*m.g*m.mix*v₀.drift m i) n := by
  simp only [Rows.recoilF,offset,Constants.mix,Rows.drift]
  split
  · field_simp [l.nz]
    ring
  · rfl

omit l in
lemma outer_step (v₀ : Rows) (m : Constants) (n : ℕ) :
    v₀.outerF m n=offset 6 (fun i => -9*m.g*v₀.mean m i) n := rfl

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
