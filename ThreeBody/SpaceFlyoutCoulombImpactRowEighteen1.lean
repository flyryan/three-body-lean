module

public import ThreeBody.SpaceFlyoutCoulombImpactRowEven2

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
lemma i8 : v₀.i 8 = -3*o.z*o.a₂*m.g := by
  rw [l.i_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.coreF1,l.coreF2,l.f6,l.coreF3,l.f4,l.coreF5,l.f2,l.f1,
    l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,l.tiltF5,l.g2,l.g1,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.d3,l.recoilF6,l.d1,outerF1,outerF2,outerF3,outerF4,l.e3,
    l.outerF6,l.e2,l.e1]
  ring

lemma e8 : v₀.e 8 =
    15*o.z^4*m.shift*m.pressure/22-48*o.z^3*o.a₂*m.pressure/77
      +45*o.z^2*m.shift*m.pressure/11-947*o.z*o.a₂^4/4851
      +104*o.z*o.a₂*m.pressure/77-o.z*o.a₂*m.g/2-3*m.shift*m.pressure/2 := by
  rw [l.e_step (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i8,l.coreF8,l.tiltF8,l.coreF1,l.coreF2,l.b6,l.coreF3,
    l.coreF4,l.b4,l.coreF5,l.coreF6,l.b2,l.b1,l.tiltF1,l.tiltF2,l.tiltF3,l.tiltF4,
    l.tiltF5,l.c2,l.c1]
  ring

lemma f8 : v₀.f 8 = -3*o.z*o.a₂*m.g/2 := by
  rw [l.f_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.i8,l.recoilF8,l.outerF8,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.a3,l.recoilF6,l.a1,outerF1,outerF2,outerF3,outerF4,
    outerF5,l.outerF6,l.b2,l.b1]
  ring

lemma b8 : v₀.b 8 =
    15*o.z^4*m.shift*m.pressure/176-6*o.z^3*o.a₂*m.pressure/77
      +45*o.z^2*m.shift*m.pressure/88-947*o.z*o.a₂^4/38808
      +13*o.z*o.a₂*m.pressure/77-o.z*o.a₂*m.g/4-3*m.shift*m.pressure/16 := by
  rw [l.b_step (by decide)]
  norm_num [l.e8,l.f8]
  ring

lemma sqDiff10 : v₀.sqDiff m 10 =
    15*o.z^4*m.shift*m.pressure/88-12*o.z^3*o.a₂*m.pressure/77
      -21*o.z^2*m.shift*m.pressure/44-947*o.z*o.a₂^4/19404
      +26*o.z*o.a₂*m.pressure/77-o.z*o.a₂*m.g/2+o.a₂^3*m.shift/63
      +m.shift*m.pressure/8 := by
  rw [Rows.sqDiff]
  norm_num [offset,l.a6,l.b8]
  ring

set_option maxHeartbeats 1400000 in
lemma drift10 : v₀.drift m 10 =
    -693*o.z^5*m.shift^4/8-2079*o.z^5*m.shift^2*m.mix/8-693*o.z^5*m.mix^2/8
      -315*o.z^4*o.a₂*m.shift^3/4-315*o.z^4*o.a₂*m.shift*m.mix/2
      -2295*o.z^4*m.shift*m.pressure/1232-15*o.z^3*o.a₂^2*m.shift^2/2
      -15*o.z^3*o.a₂^2*m.mix/2+18*o.z^3*o.a₂*m.pressure/77
      +315*o.z^3*m.shift^4/4+945*o.z^3*m.shift^2*m.mix/4
      +315*o.z^3*m.mix^2/4-105*o.z^2*o.g₃^2*m.shift/4
      +35*o.z^2*o.j₆*m.shift/12+5*o.z^2*o.a₂^3*m.shift/42
      +105*o.z^2*o.a₂*m.shift^3/2+105*o.z^2*o.a₂*m.shift*m.mix
      -3189*o.z^2*m.shift*m.pressure/616-75*o.z^2*m.shift*m.g/4
      +35*o.z*o.f₃*o.g₃*m.shift/3-35*o.z*o.g₃^2*o.a₂/12+5*o.z*o.j₆*o.a₂/12
      +947*o.z*o.a₂^4/12936+45*o.z*o.a₂^2*m.shift^2/14
      +45*o.z*o.a₂^2*m.mix/14-39*o.z*o.a₂*m.pressure/77-3*o.z*o.a₂*m.g
      -105*o.z*m.shift^4/8-315*o.z*m.shift^2*m.mix/8-105*o.z*m.mix^2/8
      -5*o.f₃^2*m.shift/6+5*o.f₃*o.g₃*o.a₂/6+35*o.g₃^2*m.shift/12
      -5*o.j₆*m.shift/12-o.a₂^3*m.shift/42-15*o.a₂*m.shift^3/4
      -15*o.a₂*m.shift*m.mix/2-3*m.shift*m.pressure/16+15*m.shift*m.g/4 := by
  rw [l.drift_step (by decide)]
  norm_num [Rows.adjustDiff,correction,Finset.sum_range_succ,l.sqDiff10,l.sqMean1,l.sqMean2,
    l.sqMean3,l.drift7,l.sqMean4,l.drift6,l.sqMean5,l.sqMean6,l.drift4,l.drift3,
    l.sqMean8,l.drift2,l.drift1,sqDiff1,l.sqDiff2,l.mean8,l.sqDiff3,l.sqDiff4,
    l.mean6,l.mean5,l.sqDiff6,l.mean4,l.sqDiff7,l.mean3,l.mean2,l.mean1,l.drift8,
    l.sqDiff5,l.drift5,l.sqDiff8]
  ring

set_option maxHeartbeats 1400000 in
lemma d12 : v₀.d 12 =
    567*o.z^5*m.shift^3*m.pressure/20+567*o.z^5*m.shift*m.mix*m.pressure/10
      +2835*o.z^4*o.a₂*m.shift^2*m.pressure/104
      +2835*o.z^4*o.a₂*m.mix*m.pressure/104+297*o.z^4*m.pressure^2/392
      +10935*o.z^3*o.a₂^2*m.shift*m.pressure/4004
      -63*o.z^3*m.shift^3*m.pressure/2-63*o.z^3*m.shift*m.mix*m.pressure
      +21*o.z^2*o.g₃^2*m.pressure/5-3*o.z^2*o.j₆*m.pressure/5
      +155*o.z^2*o.a₂^3*m.pressure/8008
      -1215*o.z^2*o.a₂*m.shift^2*m.pressure/52
      -1215*o.z^2*o.a₂*m.mix*m.pressure/52+801*o.z^2*m.pressure^2/980
      +81*o.z^2*m.pressure*m.g/25-12*o.z*o.f₃*o.g₃*m.pressure/5
      -6561*o.z*o.a₂^2*m.shift*m.pressure/4004
      +27*o.z*m.shift^3*m.pressure/4+27*o.z*m.shift*m.mix*m.pressure/2
      +6*o.f₃^2*m.pressure/25-3*o.g₃^2*m.pressure/5+3*o.j₆*m.pressure/25
      +757195*o.a₂^6/42378336-155*o.a₂^3*m.pressure/24024
      +243*o.a₂*m.shift^2*m.pressure/104+243*o.a₂*m.mix*m.pressure/104
      +21*m.pressure^2/40-27*m.pressure*m.g/25 := by
  rw [l.d_step]
  norm_num [l.a12]
  ring

set_option maxHeartbeats 1400000 in
lemma p12 : v₀.p 12 =
    -567*o.z^5*m.shift^3*m.pressure/80-567*o.z^5*m.shift*m.mix*m.pressure/40
      +945*o.z^4*o.a₂*m.shift^2*m.pressure/208
      +945*o.z^4*o.a₂*m.mix*m.pressure/208+3159*o.z^4*m.pressure^2/784
      -89235*o.z^3*o.a₂^2*m.shift*m.pressure/16016
      +63*o.z^3*m.shift^3*m.pressure/8+63*o.z^3*m.shift*m.mix*m.pressure/4
      -21*o.z^2*o.g₃^2*m.pressure/20+3*o.z^2*o.j₆*m.pressure/20
      +29745*o.z^2*o.a₂^3*m.pressure/4004
      -405*o.z^2*o.a₂*m.shift^2*m.pressure/104
      -405*o.z^2*o.a₂*m.mix*m.pressure/104-5913*o.z^2*m.pressure^2/1960
      -81*o.z^2*m.pressure*m.g/100+3*o.z*o.f₃*o.g₃*m.pressure/5
      +53541*o.z*o.a₂^2*m.shift*m.pressure/16016
      -27*o.z*m.shift^3*m.pressure/16-27*o.z*m.shift*m.mix*m.pressure/8
      -3*o.f₃^2*m.pressure/50+3*o.g₃^2*m.pressure/20-3*o.j₆*m.pressure/100
      +21129781*o.a₂^6/9417408-9915*o.a₂^3*m.pressure/4004
      +81*o.a₂*m.shift^2*m.pressure/208+81*o.a₂*m.mix*m.pressure/208
      +27*m.pressure^2/80+27*m.pressure*m.g/100 := by
  rw [l.first_cube (by decide)]
  norm_num [correction,Finset.sum_range_succ,l.a12,l.a1,l.a₂,l.p10,l.a3,l.a4,l.p8,l.a5,l.a6,
    l.p6,l.p5,l.a8,l.p4,l.p3,l.a10,l.p2,l.p1]
  ring

set_option maxHeartbeats 1400000 in
lemma coreF12 : v₀.coreF m 12 =
    567*o.z^5*m.shift^3*m.pressure/40+567*o.z^5*m.shift*m.mix*m.pressure/20
      -945*o.z^4*o.a₂*m.shift^2*m.pressure/104
      -945*o.z^4*o.a₂*m.mix*m.pressure/104-3159*o.z^4*m.pressure^2/392
      +89235*o.z^3*o.a₂^2*m.shift*m.pressure/8008
      -693*o.z^3*m.shift^3*m.pressure/4
      -693*o.z^3*m.shift*m.mix*m.pressure/2+21*o.z^2*o.g₃^2*m.pressure/10
      -3*o.z^2*o.j₆*m.pressure/10-29745*o.z^2*o.a₂^3*m.pressure/2002
      -3105*o.z^2*o.a₂*m.shift^2*m.pressure/52
      -3105*o.z^2*o.a₂*m.mix*m.pressure/52+5913*o.z^2*m.pressure^2/980
      +81*o.z^2*m.pressure*m.g/50-6*o.z*o.f₃*o.g₃*m.pressure/5
      -30375*o.z*o.a₂^2*m.shift*m.pressure/8008
      +567*o.z*m.shift^3*m.pressure/8+567*o.z*m.shift*m.mix*m.pressure/4
      +3*o.f₃^2*m.pressure/25-39*o.g₃^2*m.pressure/5+39*o.j₆*m.pressure/25
      -21129781*o.a₂^6/4708704+9915*o.a₂^3*m.pressure/2002
      +1323*o.a₂*m.shift^2*m.pressure/104+1323*o.a₂*m.mix*m.pressure/104
      -27*m.pressure^2/40-351*m.pressure*m.g/25 := by
  rw [l.diagonal (by decide)]
  norm_num [l.a12,l.low12]
  ring

lemma sqMean12 : v₀.sqMean m 12 =
    45*o.z^3*m.shift*m.mix*m.pressure/22-5*o.z^3*m.shift*m.mix*m.g/3
      +45*o.z^2*o.a₂*m.mix*m.pressure/44-3*o.z^2*o.a₂*m.mix*m.g/4
      -27*o.z*m.shift*m.mix*m.pressure/22+o.z*m.shift*m.mix*m.g
      +o.g₃^2*m.g/36-o.j₆*m.g/108+215*o.a₂^4*m.mix/25872
      -15*o.a₂*m.mix*m.pressure/44+o.a₂*m.mix*m.g/4+m.g^2/12 := by
  rw [Rows.sqMean]
  norm_num [offset,l.c12,l.a8]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
