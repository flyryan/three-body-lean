module

public import ThreeBody.SpaceFlyoutCoulombImpactRowEleven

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
lemma recoilF13 : v₀.recoilF m 13 = -45*o.z*o.g₃*m.mix*m.g+9*o.f₃*m.mix*m.g := by
  rw [l.recoil_step]
  norm_num [offset,l.drift5]
  ring

lemma outerF13 : v₀.outerF m 13 =
    315*o.z^2*o.g₃*m.mix*m.g/2-45*o.z*o.f₃*m.mix*m.g-45*o.g₃*m.mix*m.g/2 := by
  rw [outer_step]
  norm_num [offset,l.mean7]
  ring

lemma j13 : v₀.j 13 =
    -135*o.z^2*o.g₃*m.mix*m.g/7+54*o.z*o.f₃*m.mix*m.g/7+27*o.g₃*m.mix*m.g/7 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.f4,l.recoilF10,l.f₃,l.f2,l.f1,outerF1,
    outerF2,outerF3,outerF4,outerF5,l.g7,l.outerF7,l.g5,l.g4,l.outerF10,l.g₃,l.g2,
    l.g1]
  ring

lemma g13 : v₀.g 13 =
    135*o.z^2*o.g₃*m.mix*m.g/28-27*o.z*o.f₃*m.mix*m.g/14-27*o.g₃*m.mix*m.g/28 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j13,l.recoilF13,l.outerF13,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b3,l.recoilF11,l.b1,outerF1,outerF2,outerF3,outerF4,outerF5,l.c7,
    l.outerF7,l.c5,l.c4,l.outerF10,l.c3,l.c2,l.c1]
  ring

lemma c13 : v₀.c 13 =
    135*o.z^2*o.g₃*m.mix*m.g/182-27*o.z*o.f₃*m.mix*m.g/91
      -27*o.g₃*m.mix*m.g/182 := by
  rw [l.c_step (by decide)]
  norm_num [l.g13]
  ring

lemma recoilF14 : v₀.recoilF m 14 =
    315*o.z^3*m.shift^2*m.mix*m.g/2+315*o.z^3*m.mix^2*m.g/2
      +135*o.z^2*o.a₂*m.shift*m.mix*m.g/2-81*o.z*o.a₂^2*m.mix*m.g/28
      -135*o.z*m.shift^2*m.mix*m.g/2-135*o.z*m.mix^2*m.g/2
      -27*o.a₂*m.shift*m.mix*m.g/2 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift6]
  ring

lemma outerF14 : v₀.outerF m 14 =
    -2835*o.z^4*m.shift^2*m.mix*m.g/8-2835*o.z^4*m.mix^2*m.g/8
      -945*o.z^3*o.a₂*m.shift*m.mix*m.g/4-135*o.z^2*o.a₂^2*m.mix*m.g/56
      +945*o.z^2*m.shift^2*m.mix*m.g/4+945*o.z^2*m.mix^2*m.g/4
      +405*o.z*o.a₂*m.shift*m.mix*m.g/4+27*o.a₂^2*m.mix*m.g/56
      -135*m.shift^2*m.mix*m.g/8-135*m.mix^2*m.g/8 := by
  rw [outer_step]
  norm_num [offset,l.mean8]
  ring

lemma j14 : v₀.j 14 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.f4,l.recoilF11,l.f2,l.f1,outerF1,
    outerF2,outerF3,outerF4,outerF5,l.g8,l.outerF7,l.outerF8,l.g5,l.g4,l.outerF11,
    l.g2,l.g1]

lemma g14 : v₀.g 14 =
    -1575*o.z^4*m.shift^2*m.mix*m.g/88-1575*o.z^4*m.mix^2*m.g/88
      -135*o.z^3*o.a₂*m.shift*m.mix*m.g/11-81*o.z^2*o.a₂^2*m.mix*m.g/616
      +675*o.z^2*m.shift^2*m.mix*m.g/44+675*o.z^2*m.mix^2*m.g/44
      +81*o.z*o.a₂*m.shift*m.mix*m.g/11+27*o.a₂^2*m.mix*m.g/616
      -135*m.shift^2*m.mix*m.g/88-135*m.mix^2*m.g/88 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j14,l.recoilF14,l.outerF14,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b4,l.recoilF11,l.recoilF12,l.b2,l.b1,outerF1,outerF2,outerF3,
    outerF4,outerF5,l.c8,l.outerF7,l.outerF8,l.c5,l.c4,l.outerF11,l.c2,l.c1]
  ring

lemma c14 : v₀.c 14 =
    -225*o.z^4*m.shift^2*m.mix*m.g/88-225*o.z^4*m.mix^2*m.g/88
      -135*o.z^3*o.a₂*m.shift*m.mix*m.g/77-81*o.z^2*o.a₂^2*m.mix*m.g/4312
      +675*o.z^2*m.shift^2*m.mix*m.g/308+675*o.z^2*m.mix^2*m.g/308
      +81*o.z*o.a₂*m.shift*m.mix*m.g/77+27*o.a₂^2*m.mix*m.g/4312
      -135*m.shift^2*m.mix*m.g/616-135*m.mix^2*m.g/616 := by
  rw [l.c_step (by decide)]
  norm_num [l.g14]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
