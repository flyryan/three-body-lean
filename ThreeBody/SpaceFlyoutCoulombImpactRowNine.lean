module

public import ThreeBody.SpaceFlyoutCoulombImpactRowSeven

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
lemma tiltF9 : v₀.tiltF m 9 =
    -45*o.z*o.g₃*m.pressure+9*o.f₃*m.pressure := by
  rw [l.tilt_step]
  norm_num [offset,l.drift5]
  ring

lemma recoilF9 : v₀.recoilF m 9 = 0 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift1]

lemma outerF9 : v₀.outerF m 9 = 9*o.g₃*m.g := by
  rw [outer_step]
  norm_num [offset,l.mean3]
  ring

lemma h9 : v₀.h 9 = 0 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.d7,l.coreF3,l.d5,l.coreF5,l.d3,l.coreF7,l.d1,
    l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.e3,l.tiltF7,l.e1]

lemma j9 : v₀.j 9 = -6*o.g₃*m.g := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.f4,
    l.recoilF6,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,l.g4,l.outerF6,l.g₃,l.g2,
    l.g1]
  ring

lemma low9 : v₀.low m 9 = 9*o.g₃*m.pressure := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean3,l.drift3,l.a1,l.p7,l.a3,l.p5,l.a5,
    l.p3,l.a7,l.p1]
  ring

lemma a9 : v₀.a 9 =
    -15*o.z^2*o.g₃*m.pressure/14+3*o.z*o.f₃*m.pressure/7+3*o.g₃*m.pressure/14 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h9,l.low9,l.tiltF9,l.coreF1,l.a7,l.coreF3,l.a5,l.coreF5,
    l.a3,l.coreF7,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.b3,
    l.tiltF7,l.b1]
  ring

lemma g9 : v₀.g 9 = -o.g₃*m.g/2 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j9,l.recoilF9,l.outerF9,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.b1,outerF1,outerF2,
    outerF3,outerF4,l.c4,l.outerF6,l.c3,l.c2,l.c1]
  ring

lemma c9 : v₀.c 9 = -o.g₃*m.g/9 := by
  rw [l.c_step (by decide)]
  norm_num [l.g9]
  ring

lemma tiltF10 : v₀.tiltF m 10 =
    315*o.z^3*m.shift^2*m.pressure/2+315*o.z^3*m.mix*m.pressure/2
      +135*o.z^2*o.a₂*m.shift*m.pressure/2-81*o.z*o.a₂^2*m.pressure/28
      -135*o.z*m.shift^2*m.pressure/2-135*o.z*m.mix*m.pressure/2
      -27*o.a₂*m.shift*m.pressure/2 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift6]
  ring

lemma recoilF10 : v₀.recoilF m 10 = 27*o.z*m.mix*m.g := by
  rw [l.recoil_step]
  norm_num [offset,l.drift2]
  ring

lemma outerF10 : v₀.outerF m 10 = -135*o.z^2*m.mix*m.g/2+27*m.mix*m.g/2 := by
  rw [outer_step]
  norm_num [offset,l.mean4]
  ring

lemma h10 : v₀.h 10 =
    180*o.z^3*o.a₂*m.shift*m.pressure/11-129*o.z^2*o.a₂^2*m.pressure/77
      -108*o.z*o.a₂*m.shift*m.pressure/11-6065*o.a₂^5/9702
      +43*o.a₂^2*m.pressure/77 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d8,l.coreF3,l.coreF4,l.d6,l.coreF5,
    l.coreF6,l.d4,l.d3,l.coreF8,l.d2,l.d1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,
    l.tiltF5,l.tiltF6,l.e4,l.e3,l.tiltF8,l.e2,l.e1]
  ring

lemma j10 : v₀.j 10 = 0 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.f4,l.recoilF7,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,l.g4,
    l.outerF7,l.g2,l.g1]

lemma low10 : v₀.low m 10 =
    -675*o.z^3*o.a₂*m.shift*m.pressure/44+7155*o.z^2*o.a₂^2*m.pressure/616
      -135*o.z^2*m.shift^2*m.pressure/2-135*o.z^2*m.mix*m.pressure/2
      -189*o.z*o.a₂*m.shift*m.pressure/44+19237*o.a₂^5/4312
      -2385*o.a₂^2*m.pressure/616+27*m.shift^2*m.pressure/2
      +27*m.mix*m.pressure/2 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean4,l.drift4,l.a1,l.a₂,l.p8,l.a3,l.a4,
    l.p6,l.a5,l.a6,l.p4,l.p3,l.a8,l.p2,l.p1]
  ring

lemma a10 : v₀.a 10 =
    315*o.z^4*m.shift^2*m.pressure/104+315*o.z^4*m.mix*m.pressure/104
      +315*o.z^3*o.a₂*m.shift*m.pressure/143
      +75*o.z^2*o.a₂^2*m.pressure/8008-135*o.z^2*m.shift^2*m.pressure/52
      -135*o.z^2*m.mix*m.pressure/52-189*o.z*o.a₂*m.shift*m.pressure/143
      -1213*o.a₂^5/252252-25*o.a₂^2*m.pressure/8008
      +27*m.shift^2*m.pressure/104+27*m.mix*m.pressure/104 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h10,l.low10,l.tiltF10,l.coreF1,l.coreF2,l.a8,l.coreF3,
    l.coreF4,l.a6,l.coreF5,l.coreF6,l.a4,l.a3,l.coreF8,l.a₂,l.a1,l.tiltF1,l.tiltF2,
    l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.b4,l.tiltF7,l.tiltF8,l.b2,l.b1]
  ring

lemma g10 : v₀.g 10 = -81*o.z^2*m.mix*m.g/14+27*m.mix*m.g/14 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j10,l.recoilF10,l.outerF10,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.b1,outerF1,
    outerF2,outerF3,outerF4,outerF5,l.c4,l.outerF7,l.c2,l.c1]
  ring

lemma c10 : v₀.c 10 = -81*o.z^2*m.mix*m.g/70+27*m.mix*m.g/70 := by
  rw [l.c_step (by decide)]
  norm_num [l.g10]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
