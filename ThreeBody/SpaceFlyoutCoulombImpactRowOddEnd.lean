module

public import ThreeBody.SpaceFlyoutCoulombImpactRowOddHigh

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
lemma tiltF13 : v₀.tiltF m 13 =
    -945*o.z^3*o.g₃*m.shift^2*m.pressure/2-945*o.z^3*o.g₃*m.mix*m.pressure/2
      +315*o.z^2*o.f₃*m.shift^2*m.pressure/2
      +315*o.z^2*o.f₃*m.mix*m.pressure/2
      -315*o.z^2*o.g₃*o.a₂*m.shift*m.pressure/2
      +45*o.z*o.f₃*o.a₂*m.shift*m.pressure
      +135*o.z*o.g₃*o.a₂^2*m.pressure/28
      +315*o.z*o.g₃*m.shift^2*m.pressure/2+315*o.z*o.g₃*m.mix*m.pressure/2
      -27*o.f₃*o.a₂^2*m.pressure/28-45*o.f₃*m.shift^2*m.pressure/2
      -45*o.f₃*m.mix*m.pressure/2+45*o.g₃*o.a₂*m.shift*m.pressure/2 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift9]
  ring

lemma h13 : v₀.h 13 =
    -55*o.z^3*o.g₃*o.a₂*m.shift*m.pressure/2
      +165*o.z^2*o.f₃*o.a₂*m.shift*m.pressure/14
      +75*o.z^2*o.g₃*o.a₂^2*m.pressure/98-15*o.z*o.f₃*o.a₂^2*m.pressure/49
      +165*o.z*o.g₃*o.a₂*m.shift*m.pressure/14
      -33*o.f₃*o.a₂*m.shift*m.pressure/14-15*o.g₃*o.a₂^2*m.pressure/98 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d11,l.coreF3,l.coreF4,l.d9,l.coreF5,
    l.d7,l.coreF7,l.d5,l.coreF9,l.d4,l.d3,l.coreF11,l.d2,l.d1,l.tiltF1,l.tiltF2,
    l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.e7,l.tiltF7,l.tiltF8,l.e5,l.tiltF9,l.e4,
    l.e3,l.tiltF11,l.e2,l.e1]
  ring

lemma low13 : v₀.low m 13 =
    75*o.z^3*o.g₃*o.a₂*m.shift*m.pressure/4
      -225*o.z^2*o.f₃*o.a₂*m.shift*m.pressure/28
      -2925*o.z^2*o.g₃*o.a₂^2*m.pressure/392
      +315*o.z^2*o.g₃*m.shift^2*m.pressure/2
      +315*o.z^2*o.g₃*m.mix*m.pressure/2
      +585*o.z*o.f₃*o.a₂^2*m.pressure/196-45*o.z*o.f₃*m.shift^2*m.pressure
      -45*o.z*o.f₃*m.mix*m.pressure
      +405*o.z*o.g₃*o.a₂*m.shift*m.pressure/28
      -81*o.f₃*o.a₂*m.shift*m.pressure/28+585*o.g₃*o.a₂^2*m.pressure/392
      -45*o.g₃*m.shift^2*m.pressure/2-45*o.g₃*m.mix*m.pressure/2 := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean7,l.drift7,l.a1,l.a₂,l.p11,l.a3,l.a4,
    l.p9,l.a5,l.p7,l.a7,l.p5,l.a9,l.p4,l.p3,l.a11,l.p2,l.p1]
  ring

lemma a13 : v₀.a 13 =
    -945*o.z^4*o.g₃*m.shift^2*m.pressure/176
      -945*o.z^4*o.g₃*m.mix*m.pressure/176
      +105*o.z^3*o.f₃*m.shift^2*m.pressure/44
      +105*o.z^3*o.f₃*m.mix*m.pressure/44
      -65*o.z^3*o.g₃*o.a₂*m.shift*m.pressure/22
      +195*o.z^2*o.f₃*o.a₂*m.shift*m.pressure/154
      -75*o.z^2*o.g₃*o.a₂^2*m.pressure/4312
      +315*o.z^2*o.g₃*m.shift^2*m.pressure/88
      +315*o.z^2*o.g₃*m.mix*m.pressure/88
      +15*o.z*o.f₃*o.a₂^2*m.pressure/2156
      -45*o.z*o.f₃*m.shift^2*m.pressure/44-45*o.z*o.f₃*m.mix*m.pressure/44
      +195*o.z*o.g₃*o.a₂*m.shift*m.pressure/154
      -39*o.f₃*o.a₂*m.shift*m.pressure/154+15*o.g₃*o.a₂^2*m.pressure/4312
      -45*o.g₃*m.shift^2*m.pressure/176-45*o.g₃*m.mix*m.pressure/176 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h13,l.low13,l.tiltF13,l.coreF1,l.coreF2,l.a11,l.coreF3,
    l.coreF4,l.a9,l.coreF5,l.a7,l.coreF7,l.a5,l.coreF9,l.a4,l.a3,l.coreF11,l.a₂,
    l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.b7,l.tiltF7,
    l.tiltF8,l.b5,l.tiltF9,l.b4,l.tiltF10,l.b3,l.tiltF11,l.b2,l.b1]
  ring

lemma recoilF15 : v₀.recoilF m 15 =
    -315*o.z^2*o.g₃*m.shift*m.mix*m.g/2+45*o.z*o.f₃*m.shift*m.mix*m.g
      -45*o.z*o.g₃*o.a₂*m.mix*m.g/2+9*o.f₃*o.a₂*m.mix*m.g/2
      +45*o.g₃*m.shift*m.mix*m.g/2 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift7]
  ring

lemma recoilF17 : v₀.recoilF m 17 =
    -945*o.z^3*o.g₃*m.shift^2*m.mix*m.g/2-945*o.z^3*o.g₃*m.mix^2*m.g/2
      +315*o.z^2*o.f₃*m.shift^2*m.mix*m.g/2+315*o.z^2*o.f₃*m.mix^2*m.g/2
      -315*o.z^2*o.g₃*o.a₂*m.shift*m.mix*m.g/2
      +45*o.z*o.f₃*o.a₂*m.shift*m.mix*m.g+135*o.z*o.g₃*o.a₂^2*m.mix*m.g/28
      +315*o.z*o.g₃*m.shift^2*m.mix*m.g/2+315*o.z*o.g₃*m.mix^2*m.g/2
      -27*o.f₃*o.a₂^2*m.mix*m.g/28-45*o.f₃*m.shift^2*m.mix*m.g/2
      -45*o.f₃*m.mix^2*m.g/2+45*o.g₃*o.a₂*m.shift*m.mix*m.g/2 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift9]
  ring

lemma outerF17 : v₀.outerF m 17 =
    10395*o.z^4*o.g₃*m.shift^2*m.mix*m.g/8+10395*o.z^4*o.g₃*m.mix^2*m.g/8
      -945*o.z^3*o.f₃*m.shift^2*m.mix*m.g/2-945*o.z^3*o.f₃*m.mix^2*m.g/2
      +2835*o.z^3*o.g₃*o.a₂*m.shift*m.mix*m.g/4
      -945*o.z^2*o.f₃*o.a₂*m.shift*m.mix*m.g/4
      +45*o.z^2*o.g₃*o.a₂^2*m.mix*m.g/8
      -2835*o.z^2*o.g₃*m.shift^2*m.mix*m.g/4-2835*o.z^2*o.g₃*m.mix^2*m.g/4
      -45*o.z*o.f₃*o.a₂^2*m.mix*m.g/28+315*o.z*o.f₃*m.shift^2*m.mix*m.g/2
      +315*o.z*o.f₃*m.mix^2*m.g/2-945*o.z*o.g₃*o.a₂*m.shift*m.mix*m.g/4
      +135*o.f₃*o.a₂*m.shift*m.mix*m.g/4-45*o.g₃*o.a₂^2*m.mix*m.g/56
      +315*o.g₃*m.shift^2*m.mix*m.g/8+315*o.g₃*m.mix^2*m.g/8 := by
  rw [outer_step]
  norm_num [offset,l.mean11]
  ring

lemma j17 : v₀.j 17 =
    -2835*o.z^4*o.g₃*m.shift^2*m.mix*m.g/44-2835*o.z^4*o.g₃*m.mix^2*m.g/44
      +315*o.z^3*o.f₃*m.shift^2*m.mix*m.g/11+315*o.z^3*o.f₃*m.mix^2*m.g/11
      -945*o.z^3*o.g₃*o.a₂*m.shift*m.mix*m.g/22
      +405*o.z^2*o.f₃*o.a₂*m.shift*m.mix*m.g/22
      -135*o.z^2*o.g₃*o.a₂^2*m.mix*m.g/308
      +945*o.z^2*o.g₃*m.shift^2*m.mix*m.g/22+945*o.z^2*o.g₃*m.mix^2*m.g/22
      +27*o.z*o.f₃*o.a₂^2*m.mix*m.g/154
      -135*o.z*o.f₃*m.shift^2*m.mix*m.g/11-135*o.z*o.f₃*m.mix^2*m.g/11
      +405*o.z*o.g₃*o.a₂*m.shift*m.mix*m.g/22
      -81*o.f₃*o.a₂*m.shift*m.mix*m.g/22+27*o.g₃*o.a₂^2*m.mix*m.g/308
      -135*o.g₃*m.shift^2*m.mix*m.g/44-135*o.g₃*m.mix^2*m.g/44 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.recoilF10,l.f7,l.recoilF11,
    l.recoilF12,l.f5,l.f4,l.recoilF14,l.f₃,l.f2,l.f1,outerF1,outerF2,outerF3,
    outerF4,outerF5,l.g11,l.outerF7,l.outerF8,l.g8,l.g7,l.outerF11,l.g5,l.g4,
    l.outerF14,l.g₃,l.g2,l.g1]
  ring

lemma g17 : v₀.g 17 =
    6615*o.z^4*o.g₃*m.shift^2*m.mix*m.g/176+6615*o.z^4*o.g₃*m.mix^2*m.g/176
      -735*o.z^3*o.f₃*m.shift^2*m.mix*m.g/44-735*o.z^3*o.f₃*m.mix^2*m.g/44
      +855*o.z^3*o.g₃*o.a₂*m.shift*m.mix*m.g/44
      -2565*o.z^2*o.f₃*o.a₂*m.shift*m.mix*m.g/308
      +1215*o.z^2*o.g₃*o.a₂^2*m.mix*m.g/8624
      -2205*o.z^2*o.g₃*m.shift^2*m.mix*m.g/88
      -2205*o.z^2*o.g₃*m.mix^2*m.g/88-243*o.z*o.f₃*o.a₂^2*m.mix*m.g/4312
      +315*o.z*o.f₃*m.shift^2*m.mix*m.g/44+315*o.z*o.f₃*m.mix^2*m.g/44
      -2565*o.z*o.g₃*o.a₂*m.shift*m.mix*m.g/308
      +513*o.f₃*o.a₂*m.shift*m.mix*m.g/308-243*o.g₃*o.a₂^2*m.mix*m.g/8624
      +315*o.g₃*m.shift^2*m.mix*m.g/176+315*o.g₃*m.mix^2*m.g/176 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j17,l.recoilF17,l.outerF17,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b7,l.recoilF11,l.recoilF12,l.b5,l.recoilF13,l.b4,l.recoilF14,l.b3,
    l.recoilF15,l.b2,l.b1,outerF1,outerF2,outerF3,outerF4,outerF5,l.c11,l.outerF7,
    l.outerF8,l.c8,l.c7,l.outerF11,l.c5,l.c4,l.outerF14,l.c3,l.c2,l.c1]
  ring

lemma c17 : v₀.c 17 =
    6615*o.z^4*o.g₃*m.shift^2*m.mix*m.g/1496+6615*o.z^4*o.g₃*m.mix^2*m.g/1496
      -735*o.z^3*o.f₃*m.shift^2*m.mix*m.g/374
      -735*o.z^3*o.f₃*m.mix^2*m.g/374
      +855*o.z^3*o.g₃*o.a₂*m.shift*m.mix*m.g/374
      -2565*o.z^2*o.f₃*o.a₂*m.shift*m.mix*m.g/2618
      +1215*o.z^2*o.g₃*o.a₂^2*m.mix*m.g/73304
      -2205*o.z^2*o.g₃*m.shift^2*m.mix*m.g/748
      -2205*o.z^2*o.g₃*m.mix^2*m.g/748-243*o.z*o.f₃*o.a₂^2*m.mix*m.g/36652
      +315*o.z*o.f₃*m.shift^2*m.mix*m.g/374+315*o.z*o.f₃*m.mix^2*m.g/374
      -2565*o.z*o.g₃*o.a₂*m.shift*m.mix*m.g/2618
      +513*o.f₃*o.a₂*m.shift*m.mix*m.g/2618
      -243*o.g₃*o.a₂^2*m.mix*m.g/73304+315*o.g₃*m.shift^2*m.mix*m.g/1496
      +315*o.g₃*m.mix^2*m.g/1496 := by
  rw [l.c_step (by decide)]
  norm_num [l.g17]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
