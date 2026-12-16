module

public import ThreeBody.SpaceFlyoutCoulombImpactRowNine

/-! # Coefficient elimination for the signed contact signal -/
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
lemma recoilF11 : v₀.recoilF m 11 = 0 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift3]

lemma outerF11 : v₀.outerF m 11 = 0 := by
  rw [outer_step]
  norm_num [offset,l.mean5]

lemma j11 : v₀.j 11 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.f4,l.recoilF8,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,
    l.g5,l.g4,l.outerF8,l.g2,l.g1]

lemma g11 : v₀.g 11 = 0 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j11,l.recoilF11,l.outerF11,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.b1,outerF1,outerF2,outerF3,outerF4,outerF5,l.c5,l.c4,l.outerF8,l.c2,l.c1]

lemma c11 : v₀.c 11 = 0 := by
  rw [l.c_step (by decide)]
  norm_num [l.g11]

lemma recoilF12 : v₀.recoilF m 12 =
    135*o.z^2*m.shift*m.mix*m.g/2+27*o.z*o.a₂*m.mix*m.g/2
      -27*m.shift*m.mix*m.g/2 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift4]
  ring

lemma outerF12 : v₀.outerF m 12 =
    -315*o.z^3*m.shift*m.mix*m.g/2-135*o.z^2*o.a₂*m.mix*m.g/2
      +135*o.z*m.shift*m.mix*m.g/2-15*o.g₃^2*m.g/2+3*o.j₆*m.g/2
      +27*o.a₂*m.mix*m.g/2-27*m.g^2/2 := by
  rw [outer_step]
  norm_num [offset,l.mean6]
  ring

lemma j12 : v₀.j 12 = 3*o.g₃^2*m.g-o.j₆*m.g+9*m.g^2 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.f4,l.recoilF9,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,
    outerF5,l.outerF6,l.g6,l.g5,l.g4,l.outerF9,l.g₃,l.g2,l.g1]
  ring

lemma g12 : v₀.g 12 =
    -10*o.z^3*m.shift*m.mix*m.g-9*o.z^2*o.a₂*m.mix*m.g/2
      +6*o.z*m.shift*m.mix*m.g+o.g₃^2*m.g/6-o.j₆*m.g/18+3*o.a₂*m.mix*m.g/2
      +m.g^2/2 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j12,l.recoilF12,l.outerF12,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b2,l.b1,outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,l.c6,
    l.c5,l.c4,l.outerF9,l.c3,l.c2,l.c1]
  ring

lemma c12 : v₀.c 12 =
    -5*o.z^3*m.shift*m.mix*m.g/3-3*o.z^2*o.a₂*m.mix*m.g/4
      +o.z*m.shift*m.mix*m.g+o.g₃^2*m.g/36-o.j₆*m.g/108+o.a₂*m.mix*m.g/4
      +m.g^2/12 := by
  rw [l.c_step (by decide)]
  norm_num [l.g12]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
