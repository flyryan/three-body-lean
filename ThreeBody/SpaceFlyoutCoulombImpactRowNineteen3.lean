module

public import ThreeBody.SpaceFlyoutCoulombImpactRowNineteen2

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
set_option maxHeartbeats 1400000 in
lemma j19 : v₀.j 19 =
    -6237*o.z^5*o.g₃*m.shift^3*m.mix*m.g/52
      -6237*o.z^5*o.g₃*m.shift*m.mix^2*m.g/26
      +2835*o.z^4*o.f₃*m.shift^3*m.mix*m.g/52
      +2835*o.z^4*o.f₃*m.shift*m.mix^2*m.g/26
      -2835*o.z^4*o.g₃*o.a₂*m.shift^2*m.mix*m.g/26
      -2835*o.z^4*o.g₃*o.a₂*m.mix^2*m.g/26
      -405*o.z^4*o.g₃*m.mix*m.pressure*m.g/182
      +630*o.z^3*o.f₃*o.a₂*m.shift^2*m.mix*m.g/13
      +630*o.z^3*o.f₃*o.a₂*m.mix^2*m.g/13
      +81*o.z^3*o.f₃*m.mix*m.pressure*m.g/91
      -135*o.z^3*o.g₃*o.a₂^2*m.shift*m.mix*m.g/13
      +2835*o.z^3*o.g₃*m.shift^3*m.mix*m.g/26
      +2835*o.z^3*o.g₃*m.shift*m.mix^2*m.g/13
      +405*o.z^2*o.f₃*o.a₂^2*m.shift*m.mix*m.g/91
      -945*o.z^2*o.f₃*m.shift^3*m.mix*m.g/26
      -945*o.z^2*o.f₃*m.shift*m.mix^2*m.g/13-945*o.z^2*o.g₃^3*m.mix*m.g/26
      +315*o.z^2*o.g₃*o.j₆*m.mix*m.g/26+15*o.z^2*o.g₃*o.a₂^3*m.mix*m.g/91
      +945*o.z^2*o.g₃*o.a₂*m.shift^2*m.mix*m.g/13
      +945*o.z^2*o.g₃*o.a₂*m.mix^2*m.g/13
      -216*o.z^2*o.g₃*m.mix*m.pressure*m.g/91
      -38016*o.z^2*o.g₃*m.mix*m.g^2/455+315*o.z*o.f₃*o.g₃^2*m.mix*m.g/13
      -45*o.z*o.f₃*o.j₆*m.mix*m.g/13-6*o.z*o.f₃*o.a₂^3*m.mix*m.g/91
      -270*o.z*o.f₃*o.a₂*m.shift^2*m.mix*m.g/13
      -270*o.z*o.f₃*o.a₂*m.mix^2*m.g/13
      +54*o.z*o.f₃*m.mix*m.pressure*m.g/91+2322*o.z*o.f₃*m.mix*m.g^2/91
      +405*o.z*o.g₃*o.a₂^2*m.shift*m.mix*m.g/91
      -945*o.z*o.g₃*m.shift^3*m.mix*m.g/52
      -945*o.z*o.g₃*m.shift*m.mix^2*m.g/26-45*o.f₃^2*o.g₃*m.mix*m.g/13
      -81*o.f₃*o.a₂^2*m.shift*m.mix*m.g/91+135*o.f₃*m.shift^3*m.mix*m.g/52
      +135*o.f₃*m.shift*m.mix^2*m.g/26+105*o.g₃^3*m.mix*m.g/26
      -45*o.g₃*o.j₆*m.mix*m.g/26-3*o.g₃*o.a₂^3*m.mix*m.g/91
      -135*o.g₃*o.a₂*m.shift^2*m.mix*m.g/26-135*o.g₃*o.a₂*m.mix^2*m.g/26
      -27*o.g₃*m.mix*m.pressure*m.g/26+8802*o.g₃*m.mix*m.g^2/455 := by
  rw [l.j_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.recoilF1,l.recoilF2,l.recoilF3,l.recoilF4,l.recoilF5,
    l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,l.recoilF10,l.f9,l.recoilF11,
    l.recoilF12,l.f7,l.recoilF13,l.f6,l.recoilF14,l.f5,l.f4,l.recoilF16,l.f₃,l.f2,
    l.f1,outerF1,outerF2,outerF3,outerF4,outerF5,l.outerF6,l.g13,l.outerF7,
    l.outerF8,l.outerF9,l.g10,l.outerF10,l.g9,l.g8,l.g7,l.outerF13,l.g6,l.g5,l.g4,
    l.outerF16,l.g₃,l.g2,l.g1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma g19 : v₀.g 19 =
    18711*o.z^5*o.g₃*m.shift^3*m.mix*m.g/208
      +18711*o.z^5*o.g₃*m.shift*m.mix^2*m.g/104
      -8505*o.z^4*o.f₃*m.shift^3*m.mix*m.g/208
      -8505*o.z^4*o.f₃*m.shift*m.mix^2*m.g/104
      +55755*o.z^4*o.g₃*o.a₂*m.shift^2*m.mix*m.g/832
      +55755*o.z^4*o.g₃*o.a₂*m.mix^2*m.g/832
      +1377*o.z^4*o.g₃*m.mix*m.pressure*m.g/1456
      -6195*o.z^3*o.f₃*o.a₂*m.shift^2*m.mix*m.g/208
      -6195*o.z^3*o.f₃*o.a₂*m.mix^2*m.g/208
      -1377*o.z^3*o.f₃*m.mix*m.pressure*m.g/3640
      +1035*o.z^3*o.g₃*o.a₂^2*m.shift*m.mix*m.g/208
      -8505*o.z^3*o.g₃*m.shift^3*m.mix*m.g/104
      -8505*o.z^3*o.g₃*m.shift*m.mix^2*m.g/52
      -3105*o.z^2*o.f₃*o.a₂^2*m.shift*m.mix*m.g/1456
      +2835*o.z^2*o.f₃*m.shift^3*m.mix*m.g/104
      +2835*o.z^2*o.f₃*m.shift*m.mix^2*m.g/52
      +2205*o.z^2*o.g₃^3*m.mix*m.g/832-735*o.z^2*o.g₃*o.j₆*m.mix*m.g/832
      -165*o.z^2*o.g₃*o.a₂^3*m.mix*m.g/2912
      -18585*o.z^2*o.g₃*o.a₂*m.shift^2*m.mix*m.g/416
      -18585*o.z^2*o.g₃*o.a₂*m.mix^2*m.g/416
      +1269*o.z^2*o.g₃*m.mix*m.pressure*m.g/910
      +1962*o.z^2*o.g₃*m.mix*m.g^2/455-735*o.z*o.f₃*o.g₃^2*m.mix*m.g/416
      +105*o.z*o.f₃*o.j₆*m.mix*m.g/416+33*o.z*o.f₃*o.a₂^3*m.mix*m.g/1456
      +2655*o.z*o.f₃*o.a₂*m.shift^2*m.mix*m.g/208
      +2655*o.z*o.f₃*o.a₂*m.mix^2*m.g/208
      -1269*o.z*o.f₃*m.mix*m.pressure*m.g/3640-144*o.z*o.f₃*m.mix*m.g^2/91
      -3105*o.z*o.g₃*o.a₂^2*m.shift*m.mix*m.g/1456
      +2835*o.z*o.g₃*m.shift^3*m.mix*m.g/208
      +2835*o.z*o.g₃*m.shift*m.mix^2*m.g/104+105*o.f₃^2*o.g₃*m.mix*m.g/416
      +621*o.f₃*o.a₂^2*m.shift*m.mix*m.g/1456
      -405*o.f₃*m.shift^3*m.mix*m.g/208-405*o.f₃*m.shift*m.mix^2*m.g/104
      -245*o.g₃^3*m.mix*m.g/832+105*o.g₃*o.j₆*m.mix*m.g/832
      +33*o.g₃*o.a₂^3*m.mix*m.g/2912
      +2655*o.g₃*o.a₂*m.shift^2*m.mix*m.g/832
      +2655*o.g₃*o.a₂*m.mix^2*m.g/832+783*o.g₃*m.mix*m.pressure*m.g/1456
      -414*o.g₃*m.mix*m.g^2/455 := by
  rw [l.g_step (by decide) (by decide)]
  norm_num [mid,Finset.sum_range_succ,l.j19,l.recoilF19,l.outerF19,l.recoilF1,l.recoilF2,
    l.recoilF3,l.recoilF4,l.recoilF5,l.recoilF6,l.recoilF7,l.recoilF8,l.recoilF9,
    l.recoilF10,l.b9,l.recoilF11,l.recoilF12,l.b7,l.recoilF13,l.b6,l.recoilF14,l.b5,
    l.recoilF15,l.b4,l.recoilF16,l.b3,l.recoilF17,l.b2,l.b1,outerF1,outerF2,outerF3,
    outerF4,outerF5,l.outerF6,l.c13,l.outerF7,l.outerF8,l.outerF9,l.c10,l.outerF10,
    l.c9,l.c8,l.c7,l.outerF13,l.c6,l.c5,l.c4,l.outerF16,l.c3,l.c2,l.c1]
  ring

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1400000 in
lemma c19 : v₀.c 19 =
    18711*o.z^5*o.g₃*m.shift^3*m.mix*m.g/1976
      +18711*o.z^5*o.g₃*m.shift*m.mix^2*m.g/988
      -8505*o.z^4*o.f₃*m.shift^3*m.mix*m.g/1976
      -8505*o.z^4*o.f₃*m.shift*m.mix^2*m.g/988
      +55755*o.z^4*o.g₃*o.a₂*m.shift^2*m.mix*m.g/7904
      +55755*o.z^4*o.g₃*o.a₂*m.mix^2*m.g/7904
      +1377*o.z^4*o.g₃*m.mix*m.pressure*m.g/13832
      -6195*o.z^3*o.f₃*o.a₂*m.shift^2*m.mix*m.g/1976
      -6195*o.z^3*o.f₃*o.a₂*m.mix^2*m.g/1976
      -1377*o.z^3*o.f₃*m.mix*m.pressure*m.g/34580
      +1035*o.z^3*o.g₃*o.a₂^2*m.shift*m.mix*m.g/1976
      -8505*o.z^3*o.g₃*m.shift^3*m.mix*m.g/988
      -8505*o.z^3*o.g₃*m.shift*m.mix^2*m.g/494
      -3105*o.z^2*o.f₃*o.a₂^2*m.shift*m.mix*m.g/13832
      +2835*o.z^2*o.f₃*m.shift^3*m.mix*m.g/988
      +2835*o.z^2*o.f₃*m.shift*m.mix^2*m.g/494
      +2205*o.z^2*o.g₃^3*m.mix*m.g/7904-735*o.z^2*o.g₃*o.j₆*m.mix*m.g/7904
      -165*o.z^2*o.g₃*o.a₂^3*m.mix*m.g/27664
      -18585*o.z^2*o.g₃*o.a₂*m.shift^2*m.mix*m.g/3952
      -18585*o.z^2*o.g₃*o.a₂*m.mix^2*m.g/3952
      +1269*o.z^2*o.g₃*m.mix*m.pressure*m.g/8645
      +3924*o.z^2*o.g₃*m.mix*m.g^2/8645-735*o.z*o.f₃*o.g₃^2*m.mix*m.g/3952
      +105*o.z*o.f₃*o.j₆*m.mix*m.g/3952+33*o.z*o.f₃*o.a₂^3*m.mix*m.g/13832
      +2655*o.z*o.f₃*o.a₂*m.shift^2*m.mix*m.g/1976
      +2655*o.z*o.f₃*o.a₂*m.mix^2*m.g/1976
      -1269*o.z*o.f₃*m.mix*m.pressure*m.g/34580
      -288*o.z*o.f₃*m.mix*m.g^2/1729
      -3105*o.z*o.g₃*o.a₂^2*m.shift*m.mix*m.g/13832
      +2835*o.z*o.g₃*m.shift^3*m.mix*m.g/1976
      +2835*o.z*o.g₃*m.shift*m.mix^2*m.g/988
      +105*o.f₃^2*o.g₃*m.mix*m.g/3952
      +621*o.f₃*o.a₂^2*m.shift*m.mix*m.g/13832
      -405*o.f₃*m.shift^3*m.mix*m.g/1976-405*o.f₃*m.shift*m.mix^2*m.g/988
      -245*o.g₃^3*m.mix*m.g/7904+105*o.g₃*o.j₆*m.mix*m.g/7904
      +33*o.g₃*o.a₂^3*m.mix*m.g/27664
      +2655*o.g₃*o.a₂*m.shift^2*m.mix*m.g/7904
      +2655*o.g₃*o.a₂*m.mix^2*m.g/7904+783*o.g₃*m.mix*m.pressure*m.g/13832
      -828*o.g₃*m.mix*m.g^2/8645 := by
  rw [l.c_step (by decide)]
  norm_num [l.g19]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
