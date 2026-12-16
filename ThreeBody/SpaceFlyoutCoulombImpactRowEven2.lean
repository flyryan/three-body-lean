module

public import ThreeBody.SpaceFlyoutCoulombImpactRowEven1

/-! # Higher coefficients of the signed contact signal -/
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
set_option maxHeartbeats 1400000 in
lemma a12 : v₀.a 12 =
    189*o.z^5*m.shift^3*m.pressure/40+189*o.z^5*m.shift*m.mix*m.pressure/20
      +945*o.z^4*o.a₂*m.shift^2*m.pressure/208
      +945*o.z^4*o.a₂*m.mix*m.pressure/208+99*o.z^4*m.pressure^2/784
      +3645*o.z^3*o.a₂^2*m.shift*m.pressure/8008
      -21*o.z^3*m.shift^3*m.pressure/4-21*o.z^3*m.shift*m.mix*m.pressure/2
      +7*o.z^2*o.g₃^2*m.pressure/10-o.z^2*o.j₆*m.pressure/10
      +155*o.z^2*o.a₂^3*m.pressure/48048
      -405*o.z^2*o.a₂*m.shift^2*m.pressure/104
      -405*o.z^2*o.a₂*m.mix*m.pressure/104+267*o.z^2*m.pressure^2/1960
      +27*o.z^2*m.pressure*m.g/50-2*o.z*o.f₃*o.g₃*m.pressure/5
      -2187*o.z*o.a₂^2*m.shift*m.pressure/8008
      +9*o.z*m.shift^3*m.pressure/8+9*o.z*m.shift*m.mix*m.pressure/4
      +o.f₃^2*m.pressure/25-o.g₃^2*m.pressure/10+o.j₆*m.pressure/50
      +757195*o.a₂^6/254270016-155*o.a₂^3*m.pressure/144144
      +81*o.a₂*m.shift^2*m.pressure/208+81*o.a₂*m.mix*m.pressure/208
      +7*m.pressure^2/80-9*m.pressure*m.g/50 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h12,l.low12,l.tiltF12,l.coreF1,l.coreF2,l.a10,l.coreF3,
    l.coreF4,l.a8,l.coreF5,l.coreF6,l.a6,l.a5,l.coreF8,l.a4,l.a3,l.coreF10,l.a₂,
    l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.b6,l.tiltF7,
    l.tiltF8,l.b4,l.tiltF9,l.b3,l.tiltF10,l.b2,l.b1]
  ring

lemma outerF15 : v₀.outerF m 15 =
    945*o.z^3*o.g₃*m.shift*m.mix*m.g/2-315*o.z^2*o.f₃*m.shift*m.mix*m.g/2
      +315*o.z^2*o.g₃*o.a₂*m.mix*m.g/2-45*o.z*o.f₃*o.a₂*m.mix*m.g
      -315*o.z*o.g₃*m.shift*m.mix*m.g/2+45*o.f₃*m.shift*m.mix*m.g/2
      +35*o.g₃^3*m.g/6-5*o.g₃*o.j₆*m.g/2-45*o.g₃*o.a₂*m.mix*m.g/2
      +21*o.g₃*m.g^2 := by
  rw [outer_step]
  norm_num [offset,l.mean9]
  ring

lemma j15 : v₀.j 15 =
    -35*o.z^3*o.g₃*m.shift*m.mix*m.g+15*o.z^2*o.f₃*m.shift*m.mix*m.g
      -15*o.z^2*o.g₃*o.a₂*m.mix*m.g+6*o.z*o.f₃*o.a₂*m.mix*m.g
      +15*o.z*o.g₃*m.shift*m.mix*m.g-3*o.f₃*m.shift*m.mix*m.g
      -5*o.g₃^3*m.g/3+o.g₃*o.j₆*m.g+3*o.g₃*o.a₂*m.mix*m.g-8*o.g₃*m.g^2 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.recoilF10,l.f5,l.f4,l.recoilF12,
    l.f₃,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,l.g9,l.outerF7,
    l.g7,l.outerF9,l.g6,l.g5,l.g4,l.outerF12,l.g₃,l.g2,l.g1]
  ring

lemma g15 : v₀.g 15 =
    175*o.z^3*o.g₃*m.shift*m.mix*m.g/12-25*o.z^2*o.f₃*m.shift*m.mix*m.g/4
      +35*o.z^2*o.g₃*o.a₂*m.mix*m.g/8-7*o.z*o.f₃*o.a₂*m.mix*m.g/4
      -25*o.z*o.g₃*m.shift*m.mix*m.g/4+5*o.f₃*m.shift*m.mix*m.g/4
      -5*o.g₃^3*m.g/72+o.g₃*o.j₆*m.g/24-7*o.g₃*o.a₂*m.mix*m.g/8
      -o.g₃*m.g^2/3 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j15,l.recoilF15,l.outerF15,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b5,l.recoilF11,l.recoilF12,l.b3,l.recoilF13,l.b2,l.b1,outerF1,
    outerF2,outerF3,outerF4,outerF5,l.outerF6,l.c9,l.outerF7,l.c7,l.outerF9,l.c6,
    l.c5,l.c4,l.outerF12,l.c3,l.c2,l.c1]
  ring

lemma c15 : v₀.c 15 =
    35*o.z^3*o.g₃*m.shift*m.mix*m.g/18-5*o.z^2*o.f₃*m.shift*m.mix*m.g/6
      +7*o.z^2*o.g₃*o.a₂*m.mix*m.g/12-7*o.z*o.f₃*o.a₂*m.mix*m.g/30
      -5*o.z*o.g₃*m.shift*m.mix*m.g/6+o.f₃*m.shift*m.mix*m.g/6
      -o.g₃^3*m.g/108+o.g₃*o.j₆*m.g/180-7*o.g₃*o.a₂*m.mix*m.g/60
      -2*o.g₃*m.g^2/45 := by
  rw [l.c_step (by decide)]
  norm_num [l.g15]
  ring

set_option maxHeartbeats 1400000 in
lemma recoilF16 : v₀.recoilF m 16 =
    2835*o.z^4*m.shift^3*m.mix*m.g/8+2835*o.z^4*m.shift*m.mix^2*m.g/4
      +945*o.z^3*o.a₂*m.shift^2*m.mix*m.g/4+945*o.z^3*o.a₂*m.mix^2*m.g/4
      +81*o.z^3*m.mix*m.pressure*m.g/28
      +135*o.z^2*o.a₂^2*m.shift*m.mix*m.g/56
      -945*o.z^2*m.shift^3*m.mix*m.g/4-945*o.z^2*m.shift*m.mix^2*m.g/2
      +105*o.z*o.g₃^2*m.mix*m.g/2-15*o.z*o.j₆*m.mix*m.g/2
      +69*o.z*o.a₂^3*m.mix*m.g/56-405*o.z*o.a₂*m.shift^2*m.mix*m.g/4
      -405*o.z*o.a₂*m.mix^2*m.g/4+297*o.z*m.mix*m.pressure*m.g/28
      +54*o.z*m.mix*m.g^2-15*o.f₃*o.g₃*m.mix*m.g
      -27*o.a₂^2*m.shift*m.mix*m.g/56+135*m.shift^3*m.mix*m.g/8
      +135*m.shift*m.mix^2*m.g/4 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift8]
  ring

set_option maxHeartbeats 1400000 in
lemma outerF16 : v₀.outerF m 16 =
    -6237*o.z^5*m.shift^3*m.mix*m.g/8-6237*o.z^5*m.shift*m.mix^2*m.g/4
      -2835*o.z^4*o.a₂*m.shift^2*m.mix*m.g/4-2835*o.z^4*o.a₂*m.mix^2*m.g/4
      -405*o.z^4*m.mix*m.pressure*m.g/28
      -135*o.z^3*o.a₂^2*m.shift*m.mix*m.g/2
      +2835*o.z^3*m.shift^3*m.mix*m.g/4+2835*o.z^3*m.shift*m.mix^2*m.g/2
      -945*o.z^2*o.g₃^2*m.mix*m.g/4+105*o.z^2*o.j₆*m.mix*m.g/4
      +15*o.z^2*o.a₂^3*m.mix*m.g/14+945*o.z^2*o.a₂*m.shift^2*m.mix*m.g/2
      +945*o.z^2*o.a₂*m.mix^2*m.g/2-459*o.z^2*m.mix*m.pressure*m.g/14
      -6453*o.z^2*m.mix*m.g^2/35+105*o.z*o.f₃*o.g₃*m.mix*m.g
      +405*o.z*o.a₂^2*m.shift*m.mix*m.g/14-945*o.z*m.shift^3*m.mix*m.g/8
      -945*o.z*m.shift*m.mix^2*m.g/4-15*o.f₃^2*m.mix*m.g/2
      +105*o.g₃^2*m.mix*m.g/4-15*o.j₆*m.mix*m.g/4-3*o.a₂^3*m.mix*m.g/14
      -135*o.a₂*m.shift^2*m.mix*m.g/4-135*o.a₂*m.mix^2*m.g/4
      -27*m.mix*m.pressure*m.g/4+2727*m.mix*m.g^2/70 := by
  rw [outer_step]
  norm_num [offset,l.mean10]
  ring

lemma j16 : v₀.j 16 =
    63*o.z^2*o.g₃^2*m.mix*m.g/2-9*o.z^2*o.j₆*m.mix*m.g/2
      +243*o.z^2*m.mix*m.g^2/7-18*o.z*o.f₃*o.g₃*m.mix*m.g
      +9*o.f₃^2*m.mix*m.g/5-9*o.g₃^2*m.mix*m.g/2+9*o.j₆*m.mix*m.g/10
      -81*m.mix*m.g^2/7 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.recoilF10,l.f6,l.recoilF11,l.f4,
    l.recoilF13,l.f₃,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,
    l.g10,l.outerF7,l.outerF8,l.g7,l.outerF10,l.g6,l.g5,l.g4,l.outerF13,l.g₃,l.g2,
    l.g1]
  ring

set_option maxHeartbeats 1400000 in
lemma g16 : v₀.g 16 =
    -1701*o.z^5*m.shift^3*m.mix*m.g/52-1701*o.z^5*m.shift*m.mix^2*m.g/26
      -1575*o.z^4*o.a₂*m.shift^2*m.mix*m.g/52
      -1575*o.z^4*o.a₂*m.mix^2*m.g/52-243*o.z^4*m.mix*m.pressure*m.g/364
      -270*o.z^3*o.a₂^2*m.shift*m.mix*m.g/91
      +945*o.z^3*m.shift^3*m.mix*m.g/26+945*o.z^3*m.shift*m.mix^2*m.g/13
      -189*o.z^2*o.g₃^2*m.mix*m.g/52+27*o.z^2*o.j₆*m.mix*m.g/52
      +9*o.z^2*o.a₂^3*m.mix*m.g/182+675*o.z^2*o.a₂*m.shift^2*m.mix*m.g/26
      +675*o.z^2*o.a₂*m.mix^2*m.g/26-81*o.z^2*m.mix*m.pressure*m.g/91
      -2187*o.z^2*m.mix*m.g^2/910+27*o.z*o.f₃*o.g₃*m.mix*m.g/13
      +162*o.z*o.a₂^2*m.shift*m.mix*m.g/91-405*o.z*m.shift^3*m.mix*m.g/52
      -405*o.z*m.shift*m.mix^2*m.g/26-27*o.f₃^2*m.mix*m.g/130
      +27*o.g₃^2*m.mix*m.g/52-27*o.j₆*m.mix*m.g/260-3*o.a₂^3*m.mix*m.g/182
      -135*o.a₂*m.shift^2*m.mix*m.g/52-135*o.a₂*m.mix^2*m.g/52
      -27*m.mix*m.pressure*m.g/52+729*m.mix*m.g^2/910 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j16,l.recoilF16,l.outerF16,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b6,l.recoilF11,l.recoilF12,l.b4,l.recoilF13,l.b3,l.recoilF14,l.b2,
    l.b1,outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,l.c10,l.outerF7,
    l.outerF8,l.c7,l.outerF10,l.c6,l.c5,l.c4,l.outerF13,l.c3,l.c2,l.c1]
  ring

set_option maxHeartbeats 1400000 in
lemma c16 : v₀.c 16 =
    -1701*o.z^5*m.shift^3*m.mix*m.g/416-1701*o.z^5*m.shift*m.mix^2*m.g/208
      -1575*o.z^4*o.a₂*m.shift^2*m.mix*m.g/416
      -1575*o.z^4*o.a₂*m.mix^2*m.g/416-243*o.z^4*m.mix*m.pressure*m.g/2912
      -135*o.z^3*o.a₂^2*m.shift*m.mix*m.g/364
      +945*o.z^3*m.shift^3*m.mix*m.g/208+945*o.z^3*m.shift*m.mix^2*m.g/104
      -189*o.z^2*o.g₃^2*m.mix*m.g/416+27*o.z^2*o.j₆*m.mix*m.g/416
      +9*o.z^2*o.a₂^3*m.mix*m.g/1456
      +675*o.z^2*o.a₂*m.shift^2*m.mix*m.g/208
      +675*o.z^2*o.a₂*m.mix^2*m.g/208-81*o.z^2*m.mix*m.pressure*m.g/728
      -2187*o.z^2*m.mix*m.g^2/7280+27*o.z*o.f₃*o.g₃*m.mix*m.g/104
      +81*o.z*o.a₂^2*m.shift*m.mix*m.g/364-405*o.z*m.shift^3*m.mix*m.g/416
      -405*o.z*m.shift*m.mix^2*m.g/208-27*o.f₃^2*m.mix*m.g/1040
      +27*o.g₃^2*m.mix*m.g/416-27*o.j₆*m.mix*m.g/2080
      -3*o.a₂^3*m.mix*m.g/1456-135*o.a₂*m.shift^2*m.mix*m.g/416
      -135*o.a₂*m.mix^2*m.g/416-27*m.mix*m.pressure*m.g/416
      +729*m.mix*m.g^2/7280 := by
  rw [l.c_step (by decide)]
  norm_num [l.g16]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
