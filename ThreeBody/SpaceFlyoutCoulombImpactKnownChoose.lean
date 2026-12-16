module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownAffine

/-! # Reconstructing one candidate over a scalar root -/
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

/-- Exactly one row of auxiliary data to test per candidate root. Only
at order eighteen, and only if the normal test fails there, is there
a reason to try a nonzero rate. -/
def choose (M : Masses) (ℓ : ℝ) (n : ℕ) (t : ℝ) : Frame :=
  let d := seed M ℓ t
  if n=18 ∧ d.eq18≠0 then d.move d.restoring else d

/-- No quantities in this check are supplied by an unknown flight. -/
def passes (M : Masses) (ℓ : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  let d := choose M ℓ n t
  d.Valid ∧ Lift.Possible (d.atSign 1) ∧ Lift.Possible (d.atSign (-1)) ∧
    Lift.ScaleFor (d.atSign 1) M ℓ ℓ ∧ d.Levels n

variable {d₀ : Frame} (j : Standard M ℓ d₀) (l : d₀.Levels n)
include j l

omit l in
lemma normal_standard : Standard M ℓ d₀.normal := by
  refine ⟨j.toFits.normal,?_,le_rfl⟩
  rw [Frame.normal_data j.valid]
  exact normal_scale j.units d₀.increment

lemma chosen (hu : n≤19) :
    let d := choose M ℓ n (-d₀.m)
    Standard M ℓ d ∧ d.Levels n := by
  have j₀ := normal_standard j
  have h₀ := l.normal
  simp only [choose,j.origin l]
  by_cases hn : n=18
  · subst n
    by_cases he : d₀.normal.eq18=0
    · rw [ite_eq_right (fun h => h.2 he)]
      exact ⟨j₀,h₀.r12,h₀.r14,h₀.r15,h₀.r16,fun _ => h₀.r17 le_rfl,fun _ => he,by omega⟩
    rw [ite_eq_left ⟨rfl,he⟩,Frame.retrace j.valid l j.positive he]
    exact ⟨j,l⟩
  rw [ite_eq_right (fun h => hn h.1)]
  by_cases h : n≤17
  · exact ⟨j₀,h₀.lower h⟩
  obtain rfl : n=19 := by omega
  obtain ⟨hp,hq⟩ := l.quiet j.valid
  have hx : d₀.normal=d₀ := by
    simp only [Frame.normal,Frame.increment,hp,hq]
    simp
    congr 1 <;> symm <;> assumption
  rw [hx]
  exact ⟨j,l⟩

lemma accepted (hu : n≤19) : passes M ℓ n (-d₀.m) := by
  obtain ⟨h₀,hl⟩ := chosen j l hu
  exact ⟨h₀.valid,h₀.first,h₀.other,h₀.units,hl⟩

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
