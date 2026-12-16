module

public import ThreeBody.SpaceFlyoutCoulombImpactRowTwenty3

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
set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma a16 : v₀.a 16 =
    3861*o.z^7*m.shift^5*m.pressure/304
      +3861*o.z^7*m.shift^3*m.mix*m.pressure/76
      +11583*o.z^7*m.shift*m.mix^2*m.pressure/304
      +189189*o.z^6*o.a₂*m.shift^4*m.pressure/10336
      +567567*o.z^6*o.a₂*m.shift^2*m.mix*m.pressure/10336
      +189189*o.z^6*o.a₂*m.mix^2*m.pressure/10336
      +208179*o.z^6*m.shift^2*m.pressure^2/239096
      +59481*o.z^6*m.mix*m.pressure^2/86944
      +148041*o.z^5*o.a₂^2*m.shift^3*m.pressure/25840
      +148041*o.z^5*o.a₂^2*m.shift*m.mix*m.pressure/12920
      +4188735*o.z^5*o.a₂*m.shift*m.pressure^2/113809696
      -6237*o.z^5*m.shift^5*m.pressure/304
      -6237*o.z^5*m.shift^3*m.mix*m.pressure/76
      -18711*o.z^5*m.shift*m.mix^2*m.pressure/304
      +495*o.z^4*o.g₃^2*m.shift^2*m.pressure/76
      +495*o.z^4*o.g₃^2*m.mix*m.pressure/76
      -45*o.z^4*o.j₆*m.shift^2*m.pressure/76
      -45*o.z^4*o.j₆*m.mix*m.pressure/76
      +1975*o.z^4*o.a₂^3*m.shift^2*m.pressure/33592
      +1975*o.z^4*o.a₂^3*m.mix*m.pressure/33592
      +23547789*o.z^4*o.a₂^2*m.pressure^2/1394168776
      -257985*o.z^4*o.a₂*m.shift^4*m.pressure/10336
      -773955*o.z^4*o.a₂*m.shift^2*m.mix*m.pressure/10336
      -257985*o.z^4*o.a₂*m.mix^2*m.pressure/10336
      +328815*o.z^4*m.shift^2*m.pressure^2/836836
      +225*o.z^4*m.shift^2*m.pressure*m.g/76
      +150165*o.z^4*m.mix*m.pressure^2/608608
      +5877*o.z^4*m.mix*m.pressure*m.g/1862
      -90*o.z^3*o.f₃*o.g₃*m.shift^2*m.pressure/19
      -90*o.z^3*o.f₃*o.g₃*m.mix*m.pressure/19
      +14895*o.z^3*o.g₃^2*o.a₂*m.shift*m.pressure/5168
      -1655*o.z^3*o.j₆*o.a₂*m.shift*m.pressure/5168
      +1357555*o.z^3*o.a₂^4*m.shift*m.pressure/199166968
      -16449*o.z^3*o.a₂^2*m.shift^3*m.pressure/2584
      -16449*o.z^3*o.a₂^2*m.shift*m.mix*m.pressure/1292
      +34646679*o.z^3*o.a₂*m.shift*m.pressure^2/56904848
      +14895*o.z^3*o.a₂*m.shift*m.pressure*m.g/9044
      +2835*o.z^3*m.shift^5*m.pressure/304
      +2835*o.z^3*m.shift^3*m.mix*m.pressure/76
      +8505*o.z^3*m.shift*m.mix^2*m.pressure/304
      +15*o.z^2*o.f₃^2*m.shift^2*m.pressure/19
      +15*o.z^2*o.f₃^2*m.mix*m.pressure/19
      -4965*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.pressure/2584
      +2699*o.z^2*o.g₃^2*o.a₂^2*m.pressure/180880
      -135*o.z^2*o.g₃^2*m.shift^2*m.pressure/38
      -135*o.z^2*o.g₃^2*m.mix*m.pressure/38
      -2699*o.z^2*o.j₆*o.a₂^2*m.pressure/1266160
      +15*o.z^2*o.j₆*m.shift^2*m.pressure/38
      +15*o.z^2*o.j₆*m.mix*m.pressure/38
      +6112241*o.z^2*o.a₂^5*m.pressure/1195001808
      -5925*o.z^2*o.a₂^3*m.shift^2*m.pressure/117572
      -5925*o.z^2*o.a₂^3*m.mix*m.pressure/117572
      -91143411*o.z^2*o.a₂^2*m.pressure^2/6970843880
      +72873*o.z^2*o.a₂^2*m.pressure*m.g/6330800
      +85995*o.z^2*o.a₂*m.shift^4*m.pressure/10336
      +257985*o.z^2*o.a₂*m.shift^2*m.mix*m.pressure/10336
      +85995*o.z^2*o.a₂*m.mix^2*m.pressure/10336
      -10485*o.z^2*m.shift^2*m.pressure^2/128744
      -675*o.z^2*m.shift^2*m.pressure*m.g/266
      -27*o.z^2*m.mix*m.pressure^2/46816
      -12177*o.z^2*m.mix*m.pressure*m.g/4655
      +4965*o.z*o.f₃^2*o.a₂*m.shift*m.pressure/18088
      -2699*o.z*o.f₃*o.g₃*o.a₂^2*m.pressure/316540
      +30*o.z*o.f₃*o.g₃*m.shift^2*m.pressure/19
      +30*o.z*o.f₃*o.g₃*m.mix*m.pressure/19
      -4965*o.z*o.g₃^2*o.a₂*m.shift*m.pressure/5168
      +4965*o.z*o.j₆*o.a₂*m.shift*m.pressure/36176
      -814533*o.z*o.a₂^4*m.shift*m.pressure/199166968
      +49347*o.z*o.a₂^2*m.shift^3*m.pressure/36176
      +49347*o.z*o.a₂^2*m.shift*m.mix*m.pressure/18088
      +837747*o.z*o.a₂*m.shift*m.pressure^2/113809696
      -8937*o.z*o.a₂*m.shift*m.pressure*m.g/9044
      -315*o.z*m.shift^5*m.pressure/304
      -315*o.z*m.shift^3*m.mix*m.pressure/76
      -945*o.z*m.shift*m.mix^2*m.pressure/304
      +2699*o.f₃^2*o.a₂^2*m.pressure/3165400
      -15*o.f₃^2*m.shift^2*m.pressure/133-15*o.f₃^2*m.mix*m.pressure/133
      +4965*o.f₃*o.g₃*o.a₂*m.shift*m.pressure/18088
      -2699*o.g₃^2*o.a₂^2*m.pressure/1266160
      +15*o.g₃^2*m.shift^2*m.pressure/76+15*o.g₃^2*m.mix*m.pressure/76
      +2699*o.j₆*o.a₂^2*m.pressure/6330800
      -15*o.j₆*m.shift^2*m.pressure/532-15*o.j₆*m.mix*m.pressure/532
      +16542537833*o.a₂^8/12647899135872
      -6112241*o.a₂^5*m.pressure/3585005424
      +1185*o.a₂^3*m.shift^2*m.pressure/235144
      +1185*o.a₂^3*m.mix*m.pressure/235144
      +12923*o.a₂^2*m.pressure^2/10161580
      -24291*o.a₂^2*m.pressure*m.g/6330800
      -4095*o.a₂*m.shift^4*m.pressure/10336
      -12285*o.a₂*m.shift^2*m.mix*m.pressure/10336
      -4095*o.a₂*m.mix^2*m.pressure/10336-18*m.shift^2*m.pressure^2/247
      +135*m.shift^2*m.pressure*m.g/532-1161*m.mix*m.pressure^2/7904
      +2727*m.mix*m.pressure*m.g/9310 := by
  rw [l.a_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.h16,l.low16,l.tiltF16,l.coreF1,l.coreF2,l.a14,l.coreF3,
    l.coreF4,l.a12,l.coreF5,l.coreF6,l.a10,l.coreF7,l.coreF8,l.a8,l.a7,l.coreF10,
    l.a6,l.a5,l.coreF12,l.a4,l.a3,l.coreF14,l.a₂,l.a1,l.tiltF1,l.tiltF2,l.tiltF3,
    l.tiltF4,l.tiltF5,l.tiltF6,l.b10,l.tiltF7,l.tiltF8,l.b8,l.tiltF9,l.b7,l.tiltF10,
    l.b6,l.tiltF11,l.b5,l.tiltF12,l.b4,l.tiltF13,l.b3,l.tiltF14,l.b2,l.b1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma recoilF20 : v₀.recoilF m 20 =
    27027*o.z^6*m.shift^5*m.mix*m.g/16+27027*o.z^6*m.shift^3*m.mix^2*m.g/4
      +81081*o.z^6*m.shift*m.mix^3*m.g/16
      +31185*o.z^5*o.a₂*m.shift^4*m.mix*m.g/16
      +93555*o.z^5*o.a₂*m.shift^2*m.mix^2*m.g/16
      +31185*o.z^5*o.a₂*m.mix^3*m.g/16
      +73629*o.z^5*m.shift^2*m.mix*m.pressure*m.g/1144
      +120933*o.z^5*m.mix^2*m.pressure*m.g/2288
      +6075*o.z^4*o.a₂^2*m.shift^3*m.mix*m.g/16
      +6075*o.z^4*o.a₂^2*m.shift*m.mix^2*m.g/8
      -147825*o.z^4*o.a₂*m.shift*m.mix*m.pressure*m.g/32032
      -31185*o.z^4*m.shift^5*m.mix*m.g/16
      -31185*o.z^4*m.shift^3*m.mix^2*m.g/4
      -93555*o.z^4*m.shift*m.mix^3*m.g/16
      +3465*o.z^3*o.g₃^2*m.shift^2*m.mix*m.g/4
      +3465*o.z^3*o.g₃^2*m.mix^2*m.g/4
      -315*o.z^3*o.j₆*m.shift^2*m.mix*m.g/4-315*o.z^3*o.j₆*m.mix^2*m.g/4
      -75*o.z^3*o.a₂^3*m.shift^2*m.mix*m.g/8-75*o.z^3*o.a₂^3*m.mix^2*m.g/8
      +88695*o.z^3*o.a₂^2*m.mix*m.pressure*m.g/56056
      -14175*o.z^3*o.a₂*m.shift^4*m.mix*m.g/8
      -42525*o.z^3*o.a₂*m.shift^2*m.mix^2*m.g/8
      -14175*o.z^3*o.a₂*m.mix^3*m.g/8
      +555525*o.z^3*m.shift^2*m.mix*m.pressure*m.g/4004
      +945*o.z^3*m.shift^2*m.mix*m.g^2/2
      +779355*o.z^3*m.mix^2*m.pressure*m.g/8008+3672*o.z^3*m.mix^2*m.g^2/7
      -945*o.z^2*o.f₃*o.g₃*m.shift^2*m.mix*m.g/2
      -945*o.z^2*o.f₃*o.g₃*m.mix^2*m.g/2
      +945*o.z^2*o.g₃^2*o.a₂*m.shift*m.mix*m.g/4
      -105*o.z^2*o.j₆*o.a₂*m.shift*m.mix*m.g/4
      +9675*o.z^2*o.a₂^4*m.shift*m.mix*m.g/17248
      -2025*o.z^2*o.a₂^2*m.shift^3*m.mix*m.g/8
      -2025*o.z^2*o.a₂^2*m.shift*m.mix^2*m.g/4
      +747225*o.z^2*o.a₂*m.shift*m.mix*m.pressure*m.g/16016
      +675*o.z^2*o.a₂*m.shift*m.mix*m.g^2/4
      +8505*o.z^2*m.shift^5*m.mix*m.g/16
      +8505*o.z^2*m.shift^3*m.mix^2*m.g/4
      +25515*o.z^2*m.shift*m.mix^3*m.g/16
      +105*o.z*o.f₃^2*m.shift^2*m.mix*m.g/2+105*o.z*o.f₃^2*m.mix^2*m.g/2
      -105*o.z*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g
      -45*o.z*o.g₃^2*o.a₂^2*m.mix*m.g/8
      -945*o.z*o.g₃^2*m.shift^2*m.mix*m.g/4-945*o.z*o.g₃^2*m.mix^2*m.g/4
      +45*o.z*o.j₆*o.a₂^2*m.mix*m.g/56+105*o.z*o.j₆*m.shift^2*m.mix*m.g/4
      +105*o.z*o.j₆*m.mix^2*m.g/4+88911*o.z*o.a₂^5*m.mix*m.g/224224
      +225*o.z*o.a₂^3*m.shift^2*m.mix*m.g/56+225*o.z*o.a₂^3*m.mix^2*m.g/56
      -71685*o.z*o.a₂^2*m.mix*m.pressure*m.g/56056
      -81*o.z*o.a₂^2*m.mix*m.g^2/14+4725*o.z*o.a₂*m.shift^4*m.mix*m.g/16
      +14175*o.z*o.a₂*m.shift^2*m.mix^2*m.g/16
      +4725*o.z*o.a₂*m.mix^3*m.g/16
      -10611*o.z*m.shift^2*m.mix*m.pressure*m.g/728
      -405*o.z*m.shift^2*m.mix*m.g^2/2
      -93393*o.z*m.mix^2*m.pressure*m.g/16016-7452*o.z*m.mix^2*m.g^2/35
      +15*o.f₃^2*o.a₂*m.shift*m.mix*m.g/2+45*o.f₃*o.g₃*o.a₂^2*m.mix*m.g/28
      +105*o.f₃*o.g₃*m.shift^2*m.mix*m.g/2+105*o.f₃*o.g₃*m.mix^2*m.g/2
      -105*o.g₃^2*o.a₂*m.shift*m.mix*m.g/4
      +15*o.j₆*o.a₂*m.shift*m.mix*m.g/4
      -1935*o.a₂^4*m.shift*m.mix*m.g/17248
      +2025*o.a₂^2*m.shift^3*m.mix*m.g/112
      +2025*o.a₂^2*m.shift*m.mix^2*m.g/56
      +405*o.a₂*m.shift*m.mix*m.pressure*m.g/352
      -135*o.a₂*m.shift*m.mix*m.g^2/4-315*m.shift^5*m.mix*m.g/16
      -315*m.shift^3*m.mix^2*m.g/4-945*m.shift*m.mix^3*m.g/16 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift12]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
