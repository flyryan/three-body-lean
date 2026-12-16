module

public import ThreeBody.SpaceFlyoutCoulombImpactRowTwenty4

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
lemma outerF20 : v₀.outerF m 20 =
    -57915*o.z^7*m.shift^5*m.mix*m.g/16-57915*o.z^7*m.shift^3*m.mix^2*m.g/4
      -173745*o.z^7*m.shift*m.mix^3*m.g/16
      -81081*o.z^6*o.a₂*m.shift^4*m.mix*m.g/16
      -243243*o.z^6*o.a₂*m.shift^2*m.mix^2*m.g/16
      -81081*o.z^6*o.a₂*m.mix^3*m.g/16
      -930285*o.z^6*m.shift^2*m.mix*m.pressure*m.g/4576
      -373005*o.z^6*m.mix^2*m.pressure*m.g/2288
      -49005*o.z^5*o.a₂^2*m.shift^3*m.mix*m.g/32
      -49005*o.z^5*o.a₂^2*m.shift*m.mix^2*m.g/16
      -29565*o.z^5*o.a₂*m.shift*m.mix*m.pressure*m.g/2288
      +81081*o.z^5*m.shift^5*m.mix*m.g/16
      +81081*o.z^5*m.shift^3*m.mix^2*m.g/4
      +243243*o.z^5*m.shift*m.mix^3*m.g/16
      -45045*o.z^4*o.g₃^2*m.shift^2*m.mix*m.g/16
      -45045*o.z^4*o.g₃^2*m.mix^2*m.g/16
      +3465*o.z^4*o.j₆*m.shift^2*m.mix*m.g/16
      +3465*o.z^4*o.j₆*m.mix^2*m.g/16
      -225*o.z^4*o.a₂^3*m.shift^2*m.mix*m.g/16
      -225*o.z^4*o.a₂^3*m.mix^2*m.g/16
      -123525*o.z^4*o.a₂^2*m.mix*m.pressure*m.g/112112
      +93555*o.z^4*o.a₂*m.shift^4*m.mix*m.g/16
      +280665*o.z^4*o.a₂*m.shift^2*m.mix^2*m.g/16
      +93555*o.z^4*o.a₂*m.mix^3*m.g/16
      -1417095*o.z^4*m.shift^2*m.mix*m.pressure*m.g/4576
      -112185*o.z^4*m.shift^2*m.mix*m.g^2/88
      -484785*o.z^4*m.mix^2*m.pressure*m.g/2288
      -109188*o.z^4*m.mix^2*m.g^2/77
      +3465*o.z^3*o.f₃*o.g₃*m.shift^2*m.mix*m.g/2
      +3465*o.z^3*o.f₃*o.g₃*m.mix^2*m.g/2
      -10395*o.z^3*o.g₃^2*o.a₂*m.shift*m.mix*m.g/8
      +945*o.z^3*o.j₆*o.a₂*m.shift*m.mix*m.g/8
      -1725*o.z^3*o.a₂^4*m.shift*m.mix*m.g/616
      +22275*o.z^3*o.a₂^2*m.shift^3*m.mix*m.g/16
      +22275*o.z^3*o.a₂^2*m.shift*m.mix^2*m.g/8
      -1636065*o.z^3*o.a₂*m.shift*m.mix*m.pressure*m.g/8008
      -225585*o.z^3*o.a₂*m.shift*m.mix*m.g^2/308
      -31185*o.z^3*m.shift^5*m.mix*m.g/16
      -31185*o.z^3*m.shift^3*m.mix^2*m.g/4
      -93555*o.z^3*m.shift*m.mix^3*m.g/16
      -945*o.z^2*o.f₃^2*m.shift^2*m.mix*m.g/4
      -945*o.z^2*o.f₃^2*m.mix^2*m.g/4
      +2835*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/4
      -135*o.z^2*o.g₃^2*o.a₂^2*m.mix*m.g/16
      +10395*o.z^2*o.g₃^2*m.shift^2*m.mix*m.g/8
      +10395*o.z^2*o.g₃^2*m.mix^2*m.g/8+15*o.z^2*o.j₆*o.a₂^2*m.mix*m.g/16
      -945*o.z^2*o.j₆*m.shift^2*m.mix*m.g/8-945*o.z^2*o.j₆*m.mix^2*m.g/8
      +18195*o.z^2*o.a₂^5*m.mix*m.g/56056
      +75*o.z^2*o.a₂^3*m.shift^2*m.mix*m.g/8+75*o.z^2*o.a₂^3*m.mix^2*m.g/8
      +45225*o.z^2*o.a₂^2*m.mix*m.pressure*m.g/56056
      -27081*o.z^2*o.a₂^2*m.mix*m.g^2/4312
      -25515*o.z^2*o.a₂*m.shift^4*m.mix*m.g/16
      -76545*o.z^2*o.a₂*m.shift^2*m.mix^2*m.g/16
      -25515*o.z^2*o.a₂*m.mix^3*m.g/16
      +400005*o.z^2*m.shift^2*m.mix*m.pressure*m.g/4576
      +131895*o.z^2*m.shift^2*m.mix*m.g^2/154
      +107865*o.z^2*m.mix^2*m.pressure*m.g/2288
      +69957*o.z^2*m.mix^2*m.g^2/77
      -315*o.z*o.f₃^2*o.a₂*m.shift*m.mix*m.g/4
      +15*o.z*o.f₃*o.g₃*o.a₂^2*m.mix*m.g/4
      -945*o.z*o.f₃*o.g₃*m.shift^2*m.mix*m.g/2
      -945*o.z*o.f₃*o.g₃*m.mix^2*m.g/2
      +2835*o.z*o.g₃^2*o.a₂*m.shift*m.mix*m.g/8
      -315*o.z*o.j₆*o.a₂*m.shift*m.mix*m.g/8
      +5175*o.z*o.a₂^4*m.shift*m.mix*m.g/4312
      -7425*o.z*o.a₂^2*m.shift^3*m.mix*m.g/32
      -7425*o.z*o.a₂^2*m.shift*m.mix^2*m.g/16
      +161757*o.z*o.a₂*m.shift*m.mix*m.pressure*m.g/16016
      +97929*o.z*o.a₂*m.shift*m.mix*m.g^2/308
      +2835*o.z*m.shift^5*m.mix*m.g/16+2835*o.z*m.shift^3*m.mix^2*m.g/4
      +8505*o.z*m.shift*m.mix^3*m.g/16-15*o.f₃^2*o.a₂^2*m.mix*m.g/56
      +105*o.f₃^2*m.shift^2*m.mix*m.g/4+105*o.f₃^2*m.mix^2*m.g/4
      -315*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/4
      +15*o.g₃^2*o.a₂^2*m.mix*m.g/16-945*o.g₃^2*m.shift^2*m.mix*m.g/16
      -945*o.g₃^2*m.mix^2*m.g/16-15*o.j₆*o.a₂^2*m.mix*m.g/112
      +105*o.j₆*m.shift^2*m.mix*m.g/16+105*o.j₆*m.mix^2*m.g/16
      -3639*o.a₂^5*m.mix*m.g/56056-75*o.a₂^3*m.shift^2*m.mix*m.g/112
      -75*o.a₂^3*m.mix^2*m.g/112-675*o.a₂^2*m.mix*m.pressure*m.g/16016
      +2781*o.a₂^2*m.mix*m.g^2/2156+945*o.a₂*m.shift^4*m.mix*m.g/16
      +2835*o.a₂*m.shift^2*m.mix^2*m.g/16+945*o.a₂*m.mix^3*m.g/16
      +3213*m.shift^2*m.mix*m.pressure*m.g/416
      -38205*m.shift^2*m.mix*m.g^2/616+4239*m.mix^2*m.pressure*m.g/208
      -5778*m.mix^2*m.g^2/77 := by
  rw [outer_step]
  norm_num [offset,l.mean14]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma j20 : v₀.j 20 =
    1485*o.z^4*o.g₃^2*m.shift^2*m.mix*m.g/8+1485*o.z^4*o.g₃^2*m.mix^2*m.g/8
      -135*o.z^4*o.j₆*m.shift^2*m.mix*m.g/8-135*o.z^4*o.j₆*m.mix^2*m.g/8
      +4725*o.z^4*m.shift^2*m.mix*m.g^2/44+67905*o.z^4*m.mix^2*m.g^2/539
      -135*o.z^3*o.f₃*o.g₃*m.shift^2*m.mix*m.g
      -135*o.z^3*o.f₃*o.g₃*m.mix^2*m.g
      +405*o.z^3*o.g₃^2*o.a₂*m.shift*m.mix*m.g/4
      -45*o.z^3*o.j₆*o.a₂*m.shift*m.mix*m.g/4
      +810*o.z^3*o.a₂*m.shift*m.mix*m.g^2/11
      +45*o.z^2*o.f₃^2*m.shift^2*m.mix*m.g/2+45*o.z^2*o.f₃^2*m.mix^2*m.g/2
      -135*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/2
      +45*o.z^2*o.g₃^2*o.a₂^2*m.mix*m.g/56
      -405*o.z^2*o.g₃^2*m.shift^2*m.mix*m.g/4
      -405*o.z^2*o.g₃^2*m.mix^2*m.g/4-45*o.z^2*o.j₆*o.a₂^2*m.mix*m.g/392
      +45*o.z^2*o.j₆*m.shift^2*m.mix*m.g/4+45*o.z^2*o.j₆*m.mix^2*m.g/4
      +243*o.z^2*o.a₂^2*m.mix*m.g^2/308
      -2025*o.z^2*m.shift^2*m.mix*m.g^2/22-53622*o.z^2*m.mix^2*m.g^2/539
      +135*o.z*o.f₃^2*o.a₂*m.shift*m.mix*m.g/14
      -45*o.z*o.f₃*o.g₃*o.a₂^2*m.mix*m.g/98
      +45*o.z*o.f₃*o.g₃*m.shift^2*m.mix*m.g+45*o.z*o.f₃*o.g₃*m.mix^2*m.g
      -135*o.z*o.g₃^2*o.a₂*m.shift*m.mix*m.g/4
      +135*o.z*o.j₆*o.a₂*m.shift*m.mix*m.g/28
      -486*o.z*o.a₂*m.shift*m.mix*m.g^2/11+9*o.f₃^2*o.a₂^2*m.mix*m.g/196
      -45*o.f₃^2*m.shift^2*m.mix*m.g/14-45*o.f₃^2*m.mix^2*m.g/14
      +135*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/14
      -45*o.g₃^2*o.a₂^2*m.mix*m.g/392+45*o.g₃^2*m.shift^2*m.mix*m.g/8
      +45*o.g₃^2*m.mix^2*m.g/8+9*o.j₆*o.a₂^2*m.mix*m.g/392
      -45*o.j₆*m.shift^2*m.mix*m.g/56-45*o.j₆*m.mix^2*m.g/56
      -81*o.a₂^2*m.mix*m.g^2/308+405*m.shift^2*m.mix*m.g^2/44
      +6966*m.mix^2*m.g^2/539 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.recoilF10,l.f10,l.recoilF11,
    l.recoilF12,l.f8,l.recoilF13,l.f7,l.recoilF14,l.f6,l.recoilF15,l.f5,l.f4,
    l.recoilF17,l.f₃,l.f2,l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,
    l.g14,l.outerF7,l.outerF8,l.g11,l.outerF10,l.g10,l.outerF11,l.g8,l.g7,
    l.outerF14,l.g6,l.g5,l.g4,l.outerF17,l.g₃,l.g2,l.g1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma g20 : v₀.g 20 =
    -3861*o.z^7*m.shift^5*m.mix*m.g/34-7722*o.z^7*m.shift^3*m.mix^2*m.g/17
      -11583*o.z^7*m.shift*m.mix^3*m.g/34
      -43659*o.z^6*o.a₂*m.shift^4*m.mix*m.g/272
      -130977*o.z^6*o.a₂*m.shift^2*m.mix^2*m.g/272
      -43659*o.z^6*o.a₂*m.mix^3*m.g/272
      -261009*o.z^6*m.shift^2*m.mix*m.pressure*m.g/38896
      -208359*o.z^6*m.mix^2*m.pressure*m.g/38896
      -13365*o.z^5*o.a₂^2*m.shift^3*m.mix*m.g/272
      -13365*o.z^5*o.a₂^2*m.shift*m.mix^2*m.g/136
      -117855*o.z^5*o.a₂*m.shift*m.mix*m.pressure*m.g/272272
      +6237*o.z^5*m.shift^5*m.mix*m.g/34
      +12474*o.z^5*m.shift^3*m.mix^2*m.g/17
      +18711*o.z^5*m.shift*m.mix^3*m.g/34
      -14355*o.z^4*o.g₃^2*m.shift^2*m.mix*m.g/272
      -14355*o.z^4*o.g₃^2*m.mix^2*m.g/272
      +1305*o.z^4*o.j₆*m.shift^2*m.mix*m.g/272
      +1305*o.z^4*o.j₆*m.mix^2*m.g/272
      -125*o.z^4*o.a₂^3*m.shift^2*m.mix*m.g/272
      -125*o.z^4*o.a₂^3*m.mix^2*m.g/272
      -74115*o.z^4*o.a₂^2*m.mix*m.pressure*m.g/1905904
      +59535*o.z^4*o.a₂*m.shift^4*m.mix*m.g/272
      +178605*o.z^4*o.a₂*m.shift^2*m.mix^2*m.g/272
      +59535*o.z^4*o.a₂*m.mix^3*m.g/272
      -1004985*o.z^4*m.shift^2*m.mix*m.pressure*m.g/272272
      -34875*o.z^4*m.shift^2*m.mix*m.g^2/1496
      -636435*o.z^4*m.mix^2*m.pressure*m.g/272272
      -449271*o.z^4*m.mix^2*m.g^2/18326
      +1305*o.z^3*o.f₃*o.g₃*m.shift^2*m.mix*m.g/34
      +1305*o.z^3*o.f₃*o.g₃*m.mix^2*m.g/34
      -1485*o.z^3*o.g₃^2*o.a₂*m.shift*m.mix*m.g/68
      +165*o.z^3*o.j₆*o.a₂*m.shift*m.mix*m.g/68
      -1725*o.z^3*o.a₂^4*m.shift*m.mix*m.g/18326
      +7425*o.z^3*o.a₂^2*m.shift^3*m.mix*m.g/136
      +7425*o.z^3*o.a₂^2*m.shift*m.mix^2*m.g/68
      -630855*o.z^3*o.a₂*m.shift*m.mix*m.pressure*m.g/136136
      -31455*o.z^3*o.a₂*m.shift*m.mix*m.g^2/2618
      -2835*o.z^3*m.shift^5*m.mix*m.g/34
      -5670*o.z^3*m.shift^3*m.mix^2*m.g/17
      -8505*o.z^3*m.shift*m.mix^3*m.g/34
      -435*o.z^2*o.f₃^2*m.shift^2*m.mix*m.g/68
      -435*o.z^2*o.f₃^2*m.mix^2*m.g/68
      +495*o.z^2*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/34
      -225*o.z^2*o.g₃^2*o.a₂^2*m.mix*m.g/1904
      +3915*o.z^2*o.g₃^2*m.shift^2*m.mix*m.g/136
      +3915*o.z^2*o.g₃^2*m.mix^2*m.g/136
      +225*o.z^2*o.j₆*o.a₂^2*m.mix*m.g/13328
      -435*o.z^2*o.j₆*m.shift^2*m.mix*m.g/136
      -435*o.z^2*o.j₆*m.mix^2*m.g/136+10917*o.z^2*o.a₂^5*m.mix*m.g/952952
      +375*o.z^2*o.a₂^3*m.shift^2*m.mix*m.g/952
      +375*o.z^2*o.a₂^3*m.mix^2*m.g/952
      +14985*o.z^2*o.a₂^2*m.mix*m.pressure*m.g/476476
      -3159*o.z^2*o.a₂^2*m.mix*m.g^2/36652
      -19845*o.z^2*o.a₂*m.shift^4*m.mix*m.g/272
      -59535*o.z^2*o.a₂*m.shift^2*m.mix^2*m.g/272
      -19845*o.z^2*o.a₂*m.mix^3*m.g/272
      +16875*o.z^2*m.shift^2*m.mix*m.pressure*m.g/20944
      +104625*o.z^2*m.shift^2*m.mix*m.g^2/5236
      +2133*o.z^2*m.mix^2*m.pressure*m.g/20944
      +937521*o.z^2*m.mix^2*m.g^2/45815
      -495*o.z*o.f₃^2*o.a₂*m.shift*m.mix*m.g/238
      +225*o.z*o.f₃*o.g₃*o.a₂^2*m.mix*m.g/3332
      -435*o.z*o.f₃*o.g₃*m.shift^2*m.mix*m.g/34
      -435*o.z*o.f₃*o.g₃*m.mix^2*m.g/34
      +495*o.z*o.g₃^2*o.a₂*m.shift*m.mix*m.g/68
      -495*o.z*o.j₆*o.a₂*m.shift*m.mix*m.g/476
      +1035*o.z*o.a₂^4*m.shift*m.mix*m.g/18326
      -22275*o.z*o.a₂^2*m.shift^3*m.mix*m.g/1904
      -22275*o.z*o.a₂^2*m.shift*m.mix^2*m.g/952
      -23571*o.z*o.a₂*m.shift*m.mix*m.pressure*m.g/272272
      +18873*o.z*o.a₂*m.shift*m.mix*m.g^2/2618
      +315*o.z*m.shift^5*m.mix*m.g/34+630*o.z*m.shift^3*m.mix^2*m.g/17
      +945*o.z*m.shift*m.mix^3*m.g/34-45*o.f₃^2*o.a₂^2*m.mix*m.g/6664
      +435*o.f₃^2*m.shift^2*m.mix*m.g/476+435*o.f₃^2*m.mix^2*m.g/476
      -495*o.f₃*o.g₃*o.a₂*m.shift*m.mix*m.g/238
      +225*o.g₃^2*o.a₂^2*m.mix*m.g/13328
      -435*o.g₃^2*m.shift^2*m.mix*m.g/272-435*o.g₃^2*m.mix^2*m.g/272
      -45*o.j₆*o.a₂^2*m.mix*m.g/13328+435*o.j₆*m.shift^2*m.mix*m.g/1904
      +435*o.j₆*m.mix^2*m.g/1904-3639*o.a₂^5*m.mix*m.g/952952
      -75*o.a₂^3*m.shift^2*m.mix*m.g/1904-75*o.a₂^3*m.mix^2*m.g/1904
      -675*o.a₂^2*m.mix*m.pressure*m.g/272272
      +1053*o.a₂^2*m.mix*m.g^2/36652+945*o.a₂*m.shift^4*m.mix*m.g/272
      +2835*o.a₂*m.shift^2*m.mix^2*m.g/272+945*o.a₂*m.mix^3*m.g/272
      +2133*m.shift^2*m.mix*m.pressure*m.g/3536
      -20925*m.shift^2*m.mix*m.g^2/10472+4239*m.mix^2*m.pressure*m.g/3536
      -102573*m.mix^2*m.g^2/45815 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j20,l.recoilF20,l.outerF20,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b10,l.recoilF11,l.recoilF12,l.b8,l.recoilF13,l.b7,l.recoilF14,
    l.b6,l.recoilF15,l.b5,l.recoilF16,l.b4,l.recoilF17,l.b3,l.recoilF18,l.b2,l.b1,
    outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,l.c14,l.outerF7,l.outerF8,
    l.c11,l.outerF10,l.c10,l.outerF11,l.c8,l.c7,l.outerF14,l.c6,l.c5,l.c4,
    l.outerF17,l.c3,l.c2,l.c1]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
