module

public import ThreeBody.SpaceFlyoutCoulombImpactRowNineteen1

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
lemma tiltF15 : v₀.tiltF m 15 =
    -10395*o.z^4*o.g₃*m.shift^3*m.pressure/8
      -10395*o.z^4*o.g₃*m.shift*m.mix*m.pressure/4
      +945*o.z^3*o.f₃*m.shift^3*m.pressure/2
      +945*o.z^3*o.f₃*m.shift*m.mix*m.pressure
      -2835*o.z^3*o.g₃*o.a₂*m.shift^2*m.pressure/4
      -2835*o.z^3*o.g₃*o.a₂*m.mix*m.pressure/4
      -81*o.z^3*o.g₃*m.pressure^2/14
      +945*o.z^2*o.f₃*o.a₂*m.shift^2*m.pressure/4
      +945*o.z^2*o.f₃*o.a₂*m.mix*m.pressure/4
      +27*o.z^2*o.f₃*m.pressure^2/20
      -45*o.z^2*o.g₃*o.a₂^2*m.shift*m.pressure/8
      +2835*o.z^2*o.g₃*m.shift^3*m.pressure/4
      +2835*o.z^2*o.g₃*m.shift*m.mix*m.pressure/2
      +45*o.z*o.f₃*o.a₂^2*m.shift*m.pressure/28
      -315*o.z*o.f₃*m.shift^3*m.pressure/2
      -315*o.z*o.f₃*m.shift*m.mix*m.pressure-105*o.z*o.g₃^3*m.pressure/2
      +35*o.z*o.g₃*o.j₆*m.pressure/2-115*o.z*o.g₃*o.a₂^3*m.pressure/56
      +945*o.z*o.g₃*o.a₂*m.shift^2*m.pressure/4
      +945*o.z*o.g₃*o.a₂*m.mix*m.pressure/4-99*o.z*o.g₃*m.pressure^2/5
      -123*o.z*o.g₃*m.pressure*m.g+35*o.f₃*o.g₃^2*m.pressure/2
      -5*o.f₃*o.j₆*m.pressure/2+23*o.f₃*o.a₂^3*m.pressure/56
      -135*o.f₃*o.a₂*m.shift^2*m.pressure/4
      -135*o.f₃*o.a₂*m.mix*m.pressure/4+9*o.f₃*m.pressure^2/20
      +21*o.f₃*m.pressure*m.g+45*o.g₃*o.a₂^2*m.shift*m.pressure/56
      -315*o.g₃*m.shift^3*m.pressure/8-315*o.g₃*m.shift*m.mix*m.pressure/4 := by
  rw [l.tilt_step]
  norm_num [offset,l.drift11]
  ring

set_option maxHeartbeats 1400000 in
lemma h15 : v₀.h 15 =
    -12285*o.z^4*o.g₃*o.a₂*m.shift^2*m.pressure/176
      -12285*o.z^4*o.g₃*o.a₂*m.mix*m.pressure/176
      -243*o.z^4*o.g₃*m.pressure^2/28
      +1365*o.z^3*o.f₃*o.a₂*m.shift^2*m.pressure/44
      +1365*o.z^3*o.f₃*o.a₂*m.mix*m.pressure/44
      +243*o.z^3*o.f₃*m.pressure^2/70
      -3195*o.z^3*o.g₃*o.a₂^2*m.shift*m.pressure/308
      +9585*o.z^2*o.f₃*o.a₂^2*m.shift*m.pressure/2156
      -27945*o.z^2*o.g₃*o.a₂^3*m.pressure/30184
      +4095*o.z^2*o.g₃*o.a₂*m.shift^2*m.pressure/88
      +4095*o.z^2*o.g₃*o.a₂*m.mix*m.pressure/88
      -162*o.z^2*o.g₃*m.pressure^2/35
      +5589*o.z*o.f₃*o.a₂^3*m.pressure/15092
      -585*o.z*o.f₃*o.a₂*m.shift^2*m.pressure/44
      -585*o.z*o.f₃*o.a₂*m.mix*m.pressure/44+81*o.z*o.f₃*m.pressure^2/70
      +9585*o.z*o.g₃*o.a₂^2*m.shift*m.pressure/2156
      -1917*o.f₃*o.a₂^2*m.shift*m.pressure/2156
      +5589*o.g₃*o.a₂^3*m.pressure/30184
      -585*o.g₃*o.a₂*m.shift^2*m.pressure/176
      -585*o.g₃*o.a₂*m.mix*m.pressure/176-81*o.g₃*m.pressure^2/28 := by
  rw [l.h_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.d13,l.coreF3,l.coreF4,l.d11,l.coreF5,
    l.coreF6,l.d9,l.coreF7,l.d7,l.coreF9,l.d6,l.d5,l.coreF11,l.d4,l.d3,l.coreF13,
    l.d2,l.d1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.tiltF6,l.e9,l.tiltF7,
    l.tiltF8,l.e7,l.tiltF9,l.e6,l.tiltF10,l.e5,l.tiltF11,l.e4,l.e3,l.tiltF13,l.e2,
    l.e1]
  ring

set_option maxHeartbeats 1400000 in
lemma low15 : v₀.low m 15 =
    14175*o.z^4*o.g₃*o.a₂*m.shift^2*m.pressure/352
      +14175*o.z^4*o.g₃*o.a₂*m.mix*m.pressure/352
      +675*o.z^4*o.g₃*m.pressure^2/56
      -1575*o.z^3*o.f₃*o.a₂*m.shift^2*m.pressure/88
      -1575*o.z^3*o.f₃*o.a₂*m.mix*m.pressure/88
      -135*o.z^3*o.f₃*m.pressure^2/28
      -3075*o.z^3*o.g₃*o.a₂^2*m.shift*m.pressure/308
      +945*o.z^3*o.g₃*m.shift^3*m.pressure/2
      +945*o.z^3*o.g₃*m.shift*m.mix*m.pressure
      +9225*o.z^2*o.f₃*o.a₂^2*m.shift*m.pressure/2156
      -315*o.z^2*o.f₃*m.shift^3*m.pressure/2
      -315*o.z^2*o.f₃*m.shift*m.mix*m.pressure
      +559525*o.z^2*o.g₃*o.a₂^3*m.pressure/60368
      +22995*o.z^2*o.g₃*o.a₂*m.shift^2*m.pressure/176
      +22995*o.z^2*o.g₃*o.a₂*m.mix*m.pressure/176
      -45*o.z^2*o.g₃*m.pressure^2/7
      -111905*o.z*o.f₃*o.a₂^3*m.pressure/30184
      -3285*o.z*o.f₃*o.a₂*m.shift^2*m.pressure/88
      -3285*o.z*o.f₃*o.a₂*m.mix*m.pressure/88+45*o.z*o.f₃*m.pressure^2/28
      -585*o.z*o.g₃*o.a₂^2*m.shift*m.pressure/1078
      -315*o.z*o.g₃*m.shift^3*m.pressure/2
      -315*o.z*o.g₃*m.shift*m.mix*m.pressure
      +117*o.f₃*o.a₂^2*m.shift*m.pressure/1078
      +45*o.f₃*m.shift^3*m.pressure/2+45*o.f₃*m.shift*m.mix*m.pressure
      +35*o.g₃^3*m.pressure/6-5*o.g₃*o.j₆*m.pressure/2
      -111905*o.g₃*o.a₂^3*m.pressure/60368
      -7245*o.g₃*o.a₂*m.shift^2*m.pressure/352
      -7245*o.g₃*o.a₂*m.mix*m.pressure/352+45*o.g₃*m.pressure^2/56
      +21*o.g₃*m.pressure*m.g := by
  rw [l.low_step]
  norm_num [offset,correction,Finset.sum_range_succ,l.mean9,l.drift9,l.a1,l.a₂,l.p13,l.a3,l.a4,
    l.p11,l.a5,l.a6,l.p9,l.a7,l.p7,l.a9,l.p6,l.p5,l.a11,l.p4,l.p3,l.a13,l.p2,l.p1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma a15 : v₀.a 15 =
    -1155*o.z^5*o.g₃*m.shift^3*m.pressure/104
      -1155*o.z^5*o.g₃*m.shift*m.mix*m.pressure/52
      +525*o.z^4*o.f₃*m.shift^3*m.pressure/104
      +525*o.z^4*o.f₃*m.shift*m.mix*m.pressure/52
      -39375*o.z^4*o.g₃*o.a₂*m.shift^2*m.pressure/4576
      -39375*o.z^4*o.g₃*o.a₂*m.mix*m.pressure/4576
      -111*o.z^4*o.g₃*m.pressure^2/728
      +4375*o.z^3*o.f₃*o.a₂*m.shift^2*m.pressure/1144
      +4375*o.z^3*o.f₃*o.a₂*m.mix*m.pressure/1144
      +111*o.z^3*o.f₃*m.pressure^2/1820
      -16015*o.z^3*o.g₃*o.a₂^2*m.shift*m.pressure/24024
      +525*o.z^3*o.g₃*m.shift^3*m.pressure/52
      +525*o.z^3*o.g₃*m.shift*m.mix*m.pressure/26
      +16015*o.z^2*o.f₃*o.a₂^2*m.shift*m.pressure/56056
      -175*o.z^2*o.f₃*m.shift^3*m.pressure/52
      -175*o.z^2*o.f₃*m.shift*m.mix*m.pressure/26
      -35*o.z^2*o.g₃^3*m.pressure/78+35*o.z^2*o.g₃*o.j₆*m.pressure/234
      +9175*o.z^2*o.g₃*o.a₂^3*m.pressure/2354352
      +13125*o.z^2*o.g₃*o.a₂*m.shift^2*m.pressure/2288
      +13125*o.z^2*o.g₃*o.a₂*m.mix*m.pressure/2288
      -87*o.z^2*o.g₃*m.pressure^2/455-32*o.z^2*o.g₃*m.pressure*m.g/39
      +35*o.z*o.f₃*o.g₃^2*m.pressure/117-5*o.z*o.f₃*o.j₆*m.pressure/117
      -1835*o.z*o.f₃*o.a₂^3*m.pressure/1177176
      -1875*o.z*o.f₃*o.a₂*m.shift^2*m.pressure/1144
      -1875*o.z*o.f₃*o.a₂*m.mix*m.pressure/1144
      +87*o.z*o.f₃*m.pressure^2/1820+11*o.z*o.f₃*m.pressure*m.g/39
      +16015*o.z*o.g₃*o.a₂^2*m.shift*m.pressure/56056
      -175*o.z*o.g₃*m.shift^3*m.pressure/104
      -175*o.z*o.g₃*m.shift*m.mix*m.pressure/52
      -5*o.f₃^2*o.g₃*m.pressure/117
      -3203*o.f₃*o.a₂^2*m.shift*m.pressure/56056
      +25*o.f₃*m.shift^3*m.pressure/104
      +25*o.f₃*m.shift*m.mix*m.pressure/52+35*o.g₃^3*m.pressure/702
      -5*o.g₃*o.j₆*m.pressure/234-1835*o.g₃*o.a₂^3*m.pressure/2354352
      -1875*o.g₃*o.a₂*m.shift^2*m.pressure/4576
      -1875*o.g₃*o.a₂*m.mix*m.pressure/4576-57*o.g₃*m.pressure^2/728
      +7*o.g₃*m.pressure*m.g/39 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h15,l.low15,l.tiltF15,l.coreF1,l.coreF2,l.a13,l.coreF3,
    l.coreF4,l.a11,l.coreF5,l.coreF6,l.a9,l.coreF7,l.a7,l.coreF9,l.a6,l.a5,
    l.coreF11,l.a4,l.a3,l.coreF13,l.a₂,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,
    l.tiltF5,l.tiltF6,l.b9,l.tiltF7,l.tiltF8,l.b7,l.tiltF9,l.b6,l.tiltF10,l.b5,
    l.tiltF11,l.b4,l.tiltF12,l.b3,l.tiltF13,l.b2,l.b1]
  ring

set_option maxHeartbeats 1400000 in
lemma recoilF19 : v₀.recoilF m 19 =
    -10395*o.z^4*o.g₃*m.shift^3*m.mix*m.g/8
      -10395*o.z^4*o.g₃*m.shift*m.mix^2*m.g/4
      +945*o.z^3*o.f₃*m.shift^3*m.mix*m.g/2
      +945*o.z^3*o.f₃*m.shift*m.mix^2*m.g
      -2835*o.z^3*o.g₃*o.a₂*m.shift^2*m.mix*m.g/4
      -2835*o.z^3*o.g₃*o.a₂*m.mix^2*m.g/4
      -81*o.z^3*o.g₃*m.mix*m.pressure*m.g/14
      +945*o.z^2*o.f₃*o.a₂*m.shift^2*m.mix*m.g/4
      +945*o.z^2*o.f₃*o.a₂*m.mix^2*m.g/4
      +27*o.z^2*o.f₃*m.mix*m.pressure*m.g/20
      -45*o.z^2*o.g₃*o.a₂^2*m.shift*m.mix*m.g/8
      +2835*o.z^2*o.g₃*m.shift^3*m.mix*m.g/4
      +2835*o.z^2*o.g₃*m.shift*m.mix^2*m.g/2
      +45*o.z*o.f₃*o.a₂^2*m.shift*m.mix*m.g/28
      -315*o.z*o.f₃*m.shift^3*m.mix*m.g/2-315*o.z*o.f₃*m.shift*m.mix^2*m.g
      -105*o.z*o.g₃^3*m.mix*m.g/2+35*o.z*o.g₃*o.j₆*m.mix*m.g/2
      -115*o.z*o.g₃*o.a₂^3*m.mix*m.g/56
      +945*o.z*o.g₃*o.a₂*m.shift^2*m.mix*m.g/4
      +945*o.z*o.g₃*o.a₂*m.mix^2*m.g/4-99*o.z*o.g₃*m.mix*m.pressure*m.g/5
      -123*o.z*o.g₃*m.mix*m.g^2+35*o.f₃*o.g₃^2*m.mix*m.g/2
      -5*o.f₃*o.j₆*m.mix*m.g/2+23*o.f₃*o.a₂^3*m.mix*m.g/56
      -135*o.f₃*o.a₂*m.shift^2*m.mix*m.g/4-135*o.f₃*o.a₂*m.mix^2*m.g/4
      +9*o.f₃*m.mix*m.pressure*m.g/20+21*o.f₃*m.mix*m.g^2
      +45*o.g₃*o.a₂^2*m.shift*m.mix*m.g/56-315*o.g₃*m.shift^3*m.mix*m.g/8
      -315*o.g₃*m.shift*m.mix^2*m.g/4 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift11]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma outerF19 : v₀.outerF m 19 =
    27027*o.z^5*o.g₃*m.shift^3*m.mix*m.g/8
      +27027*o.z^5*o.g₃*m.shift*m.mix^2*m.g/4
      -10395*o.z^4*o.f₃*m.shift^3*m.mix*m.g/8
      -10395*o.z^4*o.f₃*m.shift*m.mix^2*m.g/4
      +10395*o.z^4*o.g₃*o.a₂*m.shift^2*m.mix*m.g/4
      +10395*o.z^4*o.g₃*o.a₂*m.mix^2*m.g/4
      +270*o.z^4*o.g₃*m.mix*m.pressure*m.g/7
      -945*o.z^3*o.f₃*o.a₂*m.shift^2*m.mix*m.g
      -945*o.z^3*o.f₃*o.a₂*m.mix^2*m.g
      -81*o.z^3*o.f₃*m.mix*m.pressure*m.g/7
      +405*o.z^3*o.g₃*o.a₂^2*m.shift*m.mix*m.g/2
      -10395*o.z^3*o.g₃*m.shift^3*m.mix*m.g/4
      -10395*o.z^3*o.g₃*m.shift*m.mix^2*m.g/2
      -135*o.z^2*o.f₃*o.a₂^2*m.shift*m.mix*m.g/2
      +2835*o.z^2*o.f₃*m.shift^3*m.mix*m.g/4
      +2835*o.z^2*o.f₃*m.shift*m.mix^2*m.g/2+1155*o.z^2*o.g₃^3*m.mix*m.g/4
      -315*o.z^2*o.g₃*o.j₆*m.mix*m.g/4-5*o.z^2*o.g₃*o.a₂^3*m.mix*m.g/2
      -2835*o.z^2*o.g₃*o.a₂*m.shift^2*m.mix*m.g/2
      -2835*o.z^2*o.g₃*o.a₂*m.mix^2*m.g/2
      +603*o.z^2*o.g₃*m.mix*m.pressure*m.g/7
      +49008*o.z^2*o.g₃*m.mix*m.g^2/91-315*o.z*o.f₃*o.g₃^2*m.mix*m.g/2
      +35*o.z*o.f₃*o.j₆*m.mix*m.g/2+5*o.z*o.f₃*o.a₂^3*m.mix*m.g/7
      +315*o.z*o.f₃*o.a₂*m.shift^2*m.mix*m.g+315*o.z*o.f₃*o.a₂*m.mix^2*m.g
      -99*o.z*o.f₃*m.mix*m.pressure*m.g/7-11967*o.z*o.f₃*m.mix*m.g^2/91
      -135*o.z*o.g₃*o.a₂^2*m.shift*m.mix*m.g/2
      +2835*o.z*o.g₃*m.shift^3*m.mix*m.g/8
      +2835*o.z*o.g₃*m.shift*m.mix^2*m.g/4+35*o.f₃^2*o.g₃*m.mix*m.g/2
      +135*o.f₃*o.a₂^2*m.shift*m.mix*m.g/14-315*o.f₃*m.shift^3*m.mix*m.g/8
      -315*o.f₃*m.shift*m.mix^2*m.g/4-105*o.g₃^3*m.mix*m.g/4
      +35*o.g₃*o.j₆*m.mix*m.g/4+5*o.g₃*o.a₂^3*m.mix*m.g/14
      +315*o.g₃*o.a₂*m.shift^2*m.mix*m.g/4+315*o.g₃*o.a₂*m.mix^2*m.g/4
      +99*o.g₃*m.mix*m.pressure*m.g/7-7797*o.g₃*m.mix*m.g^2/91 := by
  rw [outer_step]
  norm_num [offset,l.mean13]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
