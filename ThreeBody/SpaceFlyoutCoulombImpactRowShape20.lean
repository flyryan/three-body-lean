module

public import ThreeBody.SpaceFlyoutCoulombImpactRowShape19
public import ThreeBody.SpaceFlyoutCoulombImpactRowTwenty6

/-! # The physical twentieth coefficient -/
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
set_option maxHeartbeats 900000 in
set_option maxRecDepth 3800 in
def Data.c20 (b : Data) :=
  b.Λ*(34749*b.z^7*b.w^5*b.h/25840+34749*b.z^7*b.w^3*b.r*b.h/6460
    +104247*b.z^7*b.w*b.r^2*b.h/25840+14553*b.z^6*b.a*b.w^4*b.h/6460
    +43659*b.z^6*b.a*b.w^2*b.r*b.h/6460+14553*b.z^6*b.a*b.r^2*b.h/6460
    +16229979*b.z^6*b.w^2*b.h^2/81292640+137133*b.z^6*b.r*b.h^2/923780
    +42147*b.z^5*b.a^2*b.w^3*b.h/51680
    +42147*b.z^5*b.a^2*b.w*b.r*b.h/25840
    -26343*b.z^5*b.a*b.w*b.h^2/4064632-56133*b.z^5*b.w^5*b.h/25840
    -56133*b.z^5*b.w^3*b.r*b.h/6460-168399*b.z^5*b.w*b.r^2*b.h/25840
    +114939*b.z^4*b.p^2*b.w^2*b.h/10336+114939*b.z^4*b.p^2*b.r*b.h/10336
    -10449*b.z^4*b.V*b.w^2*b.h/10336-10449*b.z^4*b.V*b.r*b.h/10336
    +1725*b.z^4*b.a^3*b.w^2*b.h/134368+1725*b.z^4*b.a^3*b.r*b.h/134368
    +72505107*b.z^4*b.a^2*b.h^2/5576675104-3969*b.z^4*b.a*b.w^4*b.h/1292
    -11907*b.z^4*b.a*b.w^2*b.r*b.h/1292-3969*b.z^4*b.a*b.r^2*b.h/1292
    +2710467*b.z^4*b.w^2*b.h^2/113809696+35775*b.z^4*b.w^2*b.h*b.g/56848
    +8397*b.z^4*b.r*b.h^2/646646+2453841*b.z^4*b.r*b.h*b.g/3481940
    -10449*b.z^3*b.y*b.p*b.w^2*b.h/1292-10449*b.z^3*b.y*b.p*b.r*b.h/1292
    +32481*b.z^3*b.p^2*b.a*b.w*b.h/5168-3609*b.z^3*b.V*b.a*b.w*b.h/5168
    -517175*b.z^3*b.a^4*b.w*b.h/199166968
    -4683*b.z^3*b.a^2*b.w^3*b.h/5168-4683*b.z^3*b.a^2*b.w*b.r*b.h/2584
    +295605*b.z^3*b.a*b.w*b.h^2/2032316
    +11079*b.z^3*b.a*b.w*b.h*b.g/24871+5103*b.z^3*b.w^5*b.h/5168
    +5103*b.z^3*b.w^3*b.r*b.h/1292+15309*b.z^3*b.w*b.r^2*b.h/5168
    +3483*b.z^2*b.y^2*b.w^2*b.h/2584+3483*b.z^2*b.y^2*b.r*b.h/2584
    -10827*b.z^2*b.y*b.p*b.a*b.w*b.h/2584
    +10107*b.z^2*b.p^2*b.a^2*b.h/361760-31347*b.z^2*b.p^2*b.w^2*b.h/5168
    -31347*b.z^2*b.p^2*b.r*b.h/5168-10107*b.z^2*b.V*b.a^2*b.h/2532320
    +3483*b.z^2*b.V*b.w^2*b.h/5168+3483*b.z^2*b.V*b.r*b.h/5168
    +9351541*b.z^2*b.a^5*b.h/1493752260
    -5175*b.z^2*b.a^3*b.w^2*b.h/470288-5175*b.z^2*b.a^3*b.r*b.h/470288
    -17305089*b.z^2*b.a^2*b.h^2/1742710970
    +201393*b.z^2*b.a^2*b.h*b.g/69638800+1323*b.z^2*b.a*b.w^4*b.h/1292
    +3969*b.z^2*b.a*b.w^2*b.r*b.h/1292+1323*b.z^2*b.a*b.r^2*b.h/1292
    -7605*b.z^2*b.w^2*b.h^2/8754592-107325*b.z^2*b.w^2*b.h*b.g/198968
    +4779*b.z^2*b.r*b.h^2/497420-4958091*b.z^2*b.r*b.h*b.g/8704850
    +10827*b.z*b.y^2*b.a*b.w*b.h/18088
    -10107*b.z*b.y*b.p*b.a^2*b.h/633080+3483*b.z*b.y*b.p*b.w^2*b.h/1292
    +3483*b.z*b.y*b.p*b.r*b.h/1292-10827*b.z*b.p^2*b.a*b.w*b.h/5168
    +10827*b.z*b.V*b.a*b.w*b.h/36176+310305*b.z*b.a^4*b.w*b.h/199166968
    +2007*b.z*b.a^2*b.w^3*b.h/10336+2007*b.z*b.a^2*b.w*b.r*b.h/5168
    -26343*b.z*b.a*b.w*b.h^2/20323160-33237*b.z*b.a*b.w*b.h*b.g/124355
    -567*b.z*b.w^5*b.h/5168-567*b.z*b.w^3*b.r*b.h/1292
    -1701*b.z*b.w*b.r^2*b.h/5168+10107*b.y^2*b.a^2*b.h/6330800
    -3483*b.y^2*b.w^2*b.h/18088-3483*b.y^2*b.r*b.h/18088
    +10827*b.y*b.p*b.a*b.w*b.h/18088-10107*b.p^2*b.a^2*b.h/2532320
    +3483*b.p^2*b.w^2*b.h/10336+3483*b.p^2*b.r*b.h/10336
    +10107*b.V*b.a^2*b.h/12661600-3483*b.V*b.w^2*b.h/72352
    -3483*b.V*b.r*b.h/72352+16542537833*b.a^8/12647899135872
    -9351541*b.a^5*b.h/4481256780+1035*b.a^3*b.w^2*b.h/940576
    +1035*b.a^3*b.r*b.h/940576+582613*b.a^2*b.h^2/569048480
    -67131*b.a^2*b.h*b.g/69638800-63*b.a*b.w^4*b.h/1292
    -189*b.a*b.w^2*b.r*b.h/1292-63*b.a*b.r^2*b.h/1292
    -8433*b.w^2*b.h^2/671840+21465*b.w^2*b.h*b.g/397936
    -567*b.r*b.h^2/20995+300429*b.r*b.h*b.g/4352425)

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

set_option maxRecDepth 4600 in
set_option maxHeartbeats 6200000 in
theorem row20 {I Λ : ℝ} (hb : Balanced m I Λ) :
    signal I Λ v₀ 20=(data I Λ m o).c20 := by
  unfold Balanced at hb
  norm_num [signal,offset,l.c20,l.a16,Data.c20,data]
  linear_combination (-3861*o.z^7*m.shift^5/340-3861*o.z^7*m.shift^3*m.mix/85
      -11583*o.z^7*m.shift*m.mix^2/340-43659*o.z^6*o.a₂*m.shift^4/2720
      -130977*o.z^6*o.a₂*m.shift^2*m.mix/2720
      -43659*o.z^6*o.a₂*m.mix^2/2720
      -261009*o.z^6*m.shift^2*m.pressure/388960
      -208359*o.z^6*m.mix*m.pressure/388960
      -2673*o.z^5*o.a₂^2*m.shift^3/544-2673*o.z^5*o.a₂^2*m.shift*m.mix/272
      -23571*o.z^5*o.a₂*m.shift*m.pressure/544544+6237*o.z^5*m.shift^5/340
      +6237*o.z^5*m.shift^3*m.mix/85+18711*o.z^5*m.shift*m.mix^2/340
      -2871*o.z^4*o.g₃^2*m.shift^2/544-2871*o.z^4*o.g₃^2*m.mix/544
      +261*o.z^4*o.j₆*m.shift^2/544+261*o.z^4*o.j₆*m.mix/544
      -25*o.z^4*o.a₂^3*m.shift^2/544-25*o.z^4*o.a₂^3*m.mix/544
      -14823*o.z^4*o.a₂^2*m.pressure/3811808
      +11907*o.z^4*o.a₂*m.shift^4/544+35721*o.z^4*o.a₂*m.shift^2*m.mix/544
      +11907*o.z^4*o.a₂*m.mix^2/544
      -200997*o.z^4*m.shift^2*m.pressure/544544
      -6975*o.z^4*m.shift^2*m.g/2992-127287*o.z^4*m.mix*m.pressure/544544
      -449271*o.z^4*m.mix*m.g/183260+261*o.z^3*o.f₃*o.g₃*m.shift^2/68
      +261*o.z^3*o.f₃*o.g₃*m.mix/68-297*o.z^3*o.g₃^2*o.a₂*m.shift/136
      +33*o.z^3*o.j₆*o.a₂*m.shift/136-345*o.z^3*o.a₂^4*m.shift/36652
      +1485*o.z^3*o.a₂^2*m.shift^3/272+1485*o.z^3*o.a₂^2*m.shift*m.mix/136
      -126171*o.z^3*o.a₂*m.shift*m.pressure/272272
      -6291*o.z^3*o.a₂*m.shift*m.g/5236-567*o.z^3*m.shift^5/68
      -567*o.z^3*m.shift^3*m.mix/17-1701*o.z^3*m.shift*m.mix^2/68
      -87*o.z^2*o.f₃^2*m.shift^2/136-87*o.z^2*o.f₃^2*m.mix/136
      +99*o.z^2*o.f₃*o.g₃*o.a₂*m.shift/68-45*o.z^2*o.g₃^2*o.a₂^2/3808
      +783*o.z^2*o.g₃^2*m.shift^2/272+783*o.z^2*o.g₃^2*m.mix/272
      +45*o.z^2*o.j₆*o.a₂^2/26656-87*o.z^2*o.j₆*m.shift^2/272
      -87*o.z^2*o.j₆*m.mix/272+10917*o.z^2*o.a₂^5/9529520
      +75*o.z^2*o.a₂^3*m.shift^2/1904+75*o.z^2*o.a₂^3*m.mix/1904
      +2997*o.z^2*o.a₂^2*m.pressure/952952-3159*o.z^2*o.a₂^2*m.g/366520
      -3969*o.z^2*o.a₂*m.shift^4/544-11907*o.z^2*o.a₂*m.shift^2*m.mix/544
      -3969*o.z^2*o.a₂*m.mix^2/544+3375*o.z^2*m.shift^2*m.pressure/41888
      +20925*o.z^2*m.shift^2*m.g/10472+2133*o.z^2*m.mix*m.pressure/209440
      +937521*o.z^2*m.mix*m.g/458150-99*o.z*o.f₃^2*o.a₂*m.shift/476
      +45*o.z*o.f₃*o.g₃*o.a₂^2/6664-87*o.z*o.f₃*o.g₃*m.shift^2/68
      -87*o.z*o.f₃*o.g₃*m.mix/68+99*o.z*o.g₃^2*o.a₂*m.shift/136
      -99*o.z*o.j₆*o.a₂*m.shift/952+207*o.z*o.a₂^4*m.shift/36652
      -4455*o.z*o.a₂^2*m.shift^3/3808-4455*o.z*o.a₂^2*m.shift*m.mix/1904
      -23571*o.z*o.a₂*m.shift*m.pressure/2722720
      +18873*o.z*o.a₂*m.shift*m.g/26180+63*o.z*m.shift^5/68
      +63*o.z*m.shift^3*m.mix/17+189*o.z*m.shift*m.mix^2/68
      -9*o.f₃^2*o.a₂^2/13328+87*o.f₃^2*m.shift^2/952+87*o.f₃^2*m.mix/952
      -99*o.f₃*o.g₃*o.a₂*m.shift/476+45*o.g₃^2*o.a₂^2/26656
      -87*o.g₃^2*m.shift^2/544-87*o.g₃^2*m.mix/544-9*o.j₆*o.a₂^2/26656
      +87*o.j₆*m.shift^2/3808+87*o.j₆*m.mix/3808-3639*o.a₂^5/9529520
      -15*o.a₂^3*m.shift^2/3808-15*o.a₂^3*m.mix/3808
      -135*o.a₂^2*m.pressure/544544+1053*o.a₂^2*m.g/366520
      +189*o.a₂*m.shift^4/544+567*o.a₂*m.shift^2*m.mix/544
      +189*o.a₂*m.mix^2/544+2133*m.shift^2*m.pressure/35360
      -4185*m.shift^2*m.g/20944+4239*m.mix*m.pressure/35360
      -102573*m.mix*m.g/458150) * hb

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
