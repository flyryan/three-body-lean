module

public import ThreeBody.SpaceFlyoutCoulombImpactRowEighteen2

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
lemma recoilF18 : v₀.recoilF m 18 =
    6237*o.z^5*m.shift^4*m.mix*m.g/8+18711*o.z^5*m.shift^2*m.mix^2*m.g/8
      +6237*o.z^5*m.mix^3*m.g/8+2835*o.z^4*o.a₂*m.shift^3*m.mix*m.g/4
      +2835*o.z^4*o.a₂*m.shift*m.mix^2*m.g/2
      +20655*o.z^4*m.shift*m.mix*m.pressure*m.g/1232
      +135*o.z^3*o.a₂^2*m.shift^2*m.mix*m.g/2
      +135*o.z^3*o.a₂^2*m.mix^2*m.g/2
      -162*o.z^3*o.a₂*m.mix*m.pressure*m.g/77
      -2835*o.z^3*m.shift^4*m.mix*m.g/4-8505*o.z^3*m.shift^2*m.mix^2*m.g/4
      -2835*o.z^3*m.mix^3*m.g/4+945*o.z^2*o.g₃^2*m.shift*m.mix*m.g/4
      -105*o.z^2*o.j₆*m.shift*m.mix*m.g/4
      -15*o.z^2*o.a₂^3*m.shift*m.mix*m.g/14
      -945*o.z^2*o.a₂*m.shift^3*m.mix*m.g/2
      -945*o.z^2*o.a₂*m.shift*m.mix^2*m.g
      +28701*o.z^2*m.shift*m.mix*m.pressure*m.g/616
      +675*o.z^2*m.shift*m.mix*m.g^2/4-105*o.z*o.f₃*o.g₃*m.shift*m.mix*m.g
      +105*o.z*o.g₃^2*o.a₂*m.mix*m.g/4-15*o.z*o.j₆*o.a₂*m.mix*m.g/4
      -2841*o.z*o.a₂^4*m.mix*m.g/4312
      -405*o.z*o.a₂^2*m.shift^2*m.mix*m.g/14-405*o.z*o.a₂^2*m.mix^2*m.g/14
      +351*o.z*o.a₂*m.mix*m.pressure*m.g/77+27*o.z*o.a₂*m.mix*m.g^2
      +945*o.z*m.shift^4*m.mix*m.g/8+2835*o.z*m.shift^2*m.mix^2*m.g/8
      +945*o.z*m.mix^3*m.g/8+15*o.f₃^2*m.shift*m.mix*m.g/2
      -15*o.f₃*o.g₃*o.a₂*m.mix*m.g/2-105*o.g₃^2*m.shift*m.mix*m.g/4
      +15*o.j₆*m.shift*m.mix*m.g/4+3*o.a₂^3*m.shift*m.mix*m.g/14
      +135*o.a₂*m.shift^3*m.mix*m.g/4+135*o.a₂*m.shift*m.mix^2*m.g/2
      +27*m.shift*m.mix*m.pressure*m.g/16-135*m.shift*m.mix*m.g^2/4 := by
  rw [l.recoil_step]
  norm_num [offset,l.drift10]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma outerF18 : v₀.outerF m 18 =
    -27027*o.z^6*m.shift^4*m.mix*m.g/16-81081*o.z^6*m.shift^2*m.mix^2*m.g/16
      -27027*o.z^6*m.mix^3*m.g/16-31185*o.z^5*o.a₂*m.shift^3*m.mix*m.g/16
      -31185*o.z^5*o.a₂*m.shift*m.mix^2*m.g/8
      -10935*o.z^5*m.shift*m.mix*m.pressure*m.g/176
      -6075*o.z^4*o.a₂^2*m.shift^2*m.mix*m.g/16
      -6075*o.z^4*o.a₂^2*m.mix^2*m.g/16
      +2025*o.z^4*o.a₂*m.mix*m.pressure*m.g/616
      +31185*o.z^4*m.shift^4*m.mix*m.g/16
      +93555*o.z^4*m.shift^2*m.mix^2*m.g/16+31185*o.z^4*m.mix^3*m.g/16
      -3465*o.z^3*o.g₃^2*m.shift*m.mix*m.g/4
      +315*o.z^3*o.j₆*m.shift*m.mix*m.g/4
      +75*o.z^3*o.a₂^3*m.shift*m.mix*m.g/8
      +14175*o.z^3*o.a₂*m.shift^3*m.mix*m.g/8
      +14175*o.z^3*o.a₂*m.shift*m.mix^2*m.g/4
      -73035*o.z^3*m.shift*m.mix*m.pressure*m.g/616
      -495*o.z^3*m.shift*m.mix*m.g^2
      +945*o.z^2*o.f₃*o.g₃*m.shift*m.mix*m.g/2
      -945*o.z^2*o.g₃^2*o.a₂*m.mix*m.g/4+105*o.z^2*o.j₆*o.a₂*m.mix*m.g/4
      -9675*o.z^2*o.a₂^4*m.mix*m.g/17248
      +2025*o.z^2*o.a₂^2*m.shift^2*m.mix*m.g/8
      +2025*o.z^2*o.a₂^2*m.mix^2*m.g/8
      -10935*o.z^2*o.a₂*m.mix*m.pressure*m.g/308
      -1431*o.z^2*o.a₂*m.mix*m.g^2/8-8505*o.z^2*m.shift^4*m.mix*m.g/16
      -25515*o.z^2*m.shift^2*m.mix^2*m.g/16-8505*o.z^2*m.mix^3*m.g/16
      -105*o.z*o.f₃^2*m.shift*m.mix*m.g/2+105*o.z*o.f₃*o.g₃*o.a₂*m.mix*m.g
      +945*o.z*o.g₃^2*m.shift*m.mix*m.g/4-105*o.z*o.j₆*m.shift*m.mix*m.g/4
      -225*o.z*o.a₂^3*m.shift*m.mix*m.g/56
      -4725*o.z*o.a₂*m.shift^3*m.mix*m.g/16
      -4725*o.z*o.a₂*m.shift*m.mix^2*m.g/8
      +1863*o.z*m.shift*m.mix*m.pressure*m.g/1232
      +216*o.z*m.shift*m.mix*m.g^2-15*o.f₃^2*o.a₂*m.mix*m.g/2
      -105*o.f₃*o.g₃*m.shift*m.mix*m.g/2-35*o.g₃^4*m.g/8
      +35*o.g₃^2*o.j₆*m.g/12+105*o.g₃^2*o.a₂*m.mix*m.g/4
      -187*o.g₃^2*m.g^2/8-5*o.j₆^2*m.g/24-15*o.j₆*o.a₂*m.mix*m.g/4
      +29*o.j₆*m.g^2/8+1935*o.a₂^4*m.mix*m.g/17248
      -2025*o.a₂^2*m.shift^2*m.mix*m.g/112-2025*o.a₂^2*m.mix^2*m.g/112
      -405*o.a₂*m.mix*m.pressure*m.g/88+297*o.a₂*m.mix*m.g^2/8
      +315*m.shift^4*m.mix*m.g/16+945*m.shift^2*m.mix^2*m.g/16
      +315*m.mix^3*m.g/16-63*m.g^3/4 := by
  rw [outer_step]
  norm_num [offset,l.mean12]
  ring

set_option maxHeartbeats 1400000 in
lemma j18 : v₀.j 18 =
    315*o.z^3*o.g₃^2*m.shift*m.mix*m.g/4-35*o.z^3*o.j₆*m.shift*m.mix*m.g/4
      +60*o.z^3*m.shift*m.mix*m.g^2
      -105*o.z^2*o.f₃*o.g₃*m.shift*m.mix*m.g/2
      +105*o.z^2*o.g₃^2*o.a₂*m.mix*m.g/4-15*o.z^2*o.j₆*o.a₂*m.mix*m.g/4
      +27*o.z^2*o.a₂*m.mix*m.g^2+15*o.z*o.f₃^2*m.shift*m.mix*m.g/2
      -15*o.z*o.f₃*o.g₃*o.a₂*m.mix*m.g-105*o.z*o.g₃^2*m.shift*m.mix*m.g/4
      +15*o.z*o.j₆*m.shift*m.mix*m.g/4-36*o.z*m.shift*m.mix*m.g^2
      +3*o.f₃^2*o.a₂*m.mix*m.g/2+15*o.f₃*o.g₃*m.shift*m.mix*m.g/2
      +35*o.g₃^4*m.g/36-5*o.g₃^2*o.j₆*m.g/6-15*o.g₃^2*o.a₂*m.mix*m.g/4
      +25*o.g₃^2*m.g^2/4+o.j₆^2*m.g/12+3*o.j₆*o.a₂*m.mix*m.g/4
      -17*o.j₆*m.g^2/12-9*o.a₂*m.mix*m.g^2+6*m.g^3 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.recoilF10,l.f8,l.recoilF11,
    l.recoilF12,l.f6,l.recoilF13,l.f5,l.f4,l.recoilF15,l.f₃,l.f2,l.f1,outerF1,
    outerF2,outerF3,outerF4,outerF5,l.outerF6,l.g12,l.outerF7,l.outerF8,l.outerF9,
    l.g9,l.g8,l.g7,l.outerF12,l.g6,l.g5,l.g4,l.outerF15,l.g₃,l.g2,l.g1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma g18 : v₀.g 18 =
    -4851*o.z^6*m.shift^4*m.mix*m.g/80-14553*o.z^6*m.shift^2*m.mix^2*m.g/80
      -4851*o.z^6*m.mix^3*m.g/80-567*o.z^5*o.a₂*m.shift^3*m.mix*m.g/8
      -567*o.z^5*o.a₂*m.shift*m.mix^2*m.g/4
      -2943*o.z^5*m.shift*m.mix*m.pressure*m.g/1232
      -225*o.z^4*o.a₂^2*m.shift^2*m.mix*m.g/16
      -225*o.z^4*o.a₂^2*m.mix^2*m.g/16
      +81*o.z^4*o.a₂*m.mix*m.pressure*m.g/616
      +1323*o.z^4*m.shift^4*m.mix*m.g/16
      +3969*o.z^4*m.shift^2*m.mix^2*m.g/16+1323*o.z^4*m.mix^3*m.g/16
      -63*o.z^3*o.g₃^2*m.shift*m.mix*m.g/4
      +7*o.z^3*o.j₆*m.shift*m.mix*m.g/4
      +5*o.z^3*o.a₂^3*m.shift*m.mix*m.g/14
      +315*o.z^3*o.a₂*m.shift^3*m.mix*m.g/4
      +315*o.z^3*o.a₂*m.shift*m.mix^2*m.g/2
      -1359*o.z^3*m.shift*m.mix*m.pressure*m.g/616
      -17*o.z^3*m.shift*m.mix*m.g^2/2
      +21*o.z^2*o.f₃*o.g₃*m.shift*m.mix*m.g/2
      -7*o.z^2*o.g₃^2*o.a₂*m.mix*m.g/2+o.z^2*o.j₆*o.a₂*m.mix*m.g/2
      -387*o.z^2*o.a₂^4*m.mix*m.g/17248
      +675*o.z^2*o.a₂^2*m.shift^2*m.mix*m.g/56
      +675*o.z^2*o.a₂^2*m.mix^2*m.g/56
      -81*o.z^2*o.a₂*m.mix*m.pressure*m.g/77-99*o.z^2*o.a₂*m.mix*m.g^2/40
      -441*o.z^2*m.shift^4*m.mix*m.g/16
      -1323*o.z^2*m.shift^2*m.mix^2*m.g/16-441*o.z^2*m.mix^3*m.g/16
      -3*o.z*o.f₃^2*m.shift*m.mix*m.g/2+2*o.z*o.f₃*o.g₃*o.a₂*m.mix*m.g
      +21*o.z*o.g₃^2*m.shift*m.mix*m.g/4-3*o.z*o.j₆*m.shift*m.mix*m.g/4
      -3*o.z*o.a₂^3*m.shift*m.mix*m.g/14
      -135*o.z*o.a₂*m.shift^3*m.mix*m.g/8
      -135*o.z*o.a₂*m.shift*m.mix^2*m.g/4
      -2943*o.z*m.shift*m.mix*m.pressure*m.g/6160
      +51*o.z*m.shift*m.mix*m.g^2/10-o.f₃^2*o.a₂*m.mix*m.g/5
      -3*o.f₃*o.g₃*m.shift*m.mix*m.g/2+7*o.g₃^4*m.g/216-o.g₃^2*o.j₆*m.g/36
      +o.g₃^2*o.a₂*m.mix*m.g/2+5*o.g₃^2*m.g^2/24+o.j₆^2*m.g/360
      -o.j₆*o.a₂*m.mix*m.g/10-17*o.j₆*m.g^2/360+129*o.a₂^4*m.mix*m.g/17248
      -135*o.a₂^2*m.shift^2*m.mix*m.g/112-135*o.a₂^2*m.mix^2*m.g/112
      -27*o.a₂*m.mix*m.pressure*m.g/88+33*o.a₂*m.mix*m.g^2/40
      +21*m.shift^4*m.mix*m.g/16+63*m.shift^2*m.mix^2*m.g/16
      +21*m.mix^3*m.g/16+m.g^3/5 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j18,l.recoilF18,l.outerF18,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b8,l.recoilF11,l.recoilF12,l.b6,l.recoilF13,l.b5,l.recoilF14,l.b4,
    l.recoilF15,l.b3,l.recoilF16,l.b2,l.b1,outerF1,outerF2,outerF3,outerF4,outerF5,
    l.outerF6,l.c12,l.outerF7,l.outerF8,l.outerF9,l.c9,l.c8,l.c7,l.outerF12,l.c6,
    l.c5,l.c4,l.outerF15,l.c3,l.c2,l.c1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
lemma c18 : v₀.c 18 =
    -539*o.z^6*m.shift^4*m.mix*m.g/80-1617*o.z^6*m.shift^2*m.mix^2*m.g/80
      -539*o.z^6*m.mix^3*m.g/80-63*o.z^5*o.a₂*m.shift^3*m.mix*m.g/8
      -63*o.z^5*o.a₂*m.shift*m.mix^2*m.g/4
      -327*o.z^5*m.shift*m.mix*m.pressure*m.g/1232
      -25*o.z^4*o.a₂^2*m.shift^2*m.mix*m.g/16
      -25*o.z^4*o.a₂^2*m.mix^2*m.g/16
      +9*o.z^4*o.a₂*m.mix*m.pressure*m.g/616
      +147*o.z^4*m.shift^4*m.mix*m.g/16+441*o.z^4*m.shift^2*m.mix^2*m.g/16
      +147*o.z^4*m.mix^3*m.g/16-7*o.z^3*o.g₃^2*m.shift*m.mix*m.g/4
      +7*o.z^3*o.j₆*m.shift*m.mix*m.g/36
      +5*o.z^3*o.a₂^3*m.shift*m.mix*m.g/126
      +35*o.z^3*o.a₂*m.shift^3*m.mix*m.g/4
      +35*o.z^3*o.a₂*m.shift*m.mix^2*m.g/2
      -151*o.z^3*m.shift*m.mix*m.pressure*m.g/616
      -17*o.z^3*m.shift*m.mix*m.g^2/18
      +7*o.z^2*o.f₃*o.g₃*m.shift*m.mix*m.g/6
      -7*o.z^2*o.g₃^2*o.a₂*m.mix*m.g/18+o.z^2*o.j₆*o.a₂*m.mix*m.g/18
      -43*o.z^2*o.a₂^4*m.mix*m.g/17248
      +75*o.z^2*o.a₂^2*m.shift^2*m.mix*m.g/56
      +75*o.z^2*o.a₂^2*m.mix^2*m.g/56-9*o.z^2*o.a₂*m.mix*m.pressure*m.g/77
      -11*o.z^2*o.a₂*m.mix*m.g^2/40-49*o.z^2*m.shift^4*m.mix*m.g/16
      -147*o.z^2*m.shift^2*m.mix^2*m.g/16-49*o.z^2*m.mix^3*m.g/16
      -o.z*o.f₃^2*m.shift*m.mix*m.g/6+2*o.z*o.f₃*o.g₃*o.a₂*m.mix*m.g/9
      +7*o.z*o.g₃^2*m.shift*m.mix*m.g/12-o.z*o.j₆*m.shift*m.mix*m.g/12
      -o.z*o.a₂^3*m.shift*m.mix*m.g/42-15*o.z*o.a₂*m.shift^3*m.mix*m.g/8
      -15*o.z*o.a₂*m.shift*m.mix^2*m.g/4
      -327*o.z*m.shift*m.mix*m.pressure*m.g/6160
      +17*o.z*m.shift*m.mix*m.g^2/30-o.f₃^2*o.a₂*m.mix*m.g/45
      -o.f₃*o.g₃*m.shift*m.mix*m.g/6+7*o.g₃^4*m.g/1944-o.g₃^2*o.j₆*m.g/324
      +o.g₃^2*o.a₂*m.mix*m.g/18+5*o.g₃^2*m.g^2/216+o.j₆^2*m.g/3240
      -o.j₆*o.a₂*m.mix*m.g/90-17*o.j₆*m.g^2/3240+43*o.a₂^4*m.mix*m.g/51744
      -15*o.a₂^2*m.shift^2*m.mix*m.g/112-15*o.a₂^2*m.mix^2*m.g/112
      -3*o.a₂*m.mix*m.pressure*m.g/88+11*o.a₂*m.mix*m.g^2/120
      +7*m.shift^4*m.mix*m.g/48+7*m.shift^2*m.mix^2*m.g/16
      +7*m.mix^3*m.g/48+m.g^3/45 := by
  rw [l.c_step (by decide)]
  norm_num [l.g18]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
