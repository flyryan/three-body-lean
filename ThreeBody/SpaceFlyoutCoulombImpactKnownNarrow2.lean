module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow1

/-! # Narrow chart coefficient enclosures, group 3 -/
@[expose] public section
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
namespace Resolution

namespace Narrow

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable def P16 (a N T D : ℝ) : ℝ :=
  D*(D*(-69072449846400*T - 4109056431480) + T*(92019471223680 - 113377410946800*T) +
    1625023780380) + N*(D*(D*T*(423753695164800*T - 44093122393320) + T*(T*(849969041922000*T -
    919477670791680) + 77142697058700) - 5512560522840) + N*(D*(D*T^2*(232485909135480 -
    555485905054080*T) + T*(T*(T*(2923803026464320 - 2615030126588880*T) - 547201378252620) +
    36062132883420)) + N*(D*(D*T^3*(610705883347560 - 416013715877760*T) +
    T^2*(T*(T*(2747040126470640*T - 3152295148242240) + 228113813300100) - 36677527191900)) +
    T*(T*(T*(T*(1640123786901600 - 1479460049727660*T) - 190622944696275) + 25293645351100) +
    6254325855020)) + T*(T*(T*(1411677596429100*T - 1238444422094880) + 157942207079930) -
    18681005808150) - 2161498669840) + T*(T*(300669980410800 - 415683668099700*T) - 21768502399735)
    + 1696852316950) + T*(50130260680500*T - 27912173168880) + a*(D*(D*(-158035171694400*T -
    44093122393320) + T*(2321736337720800*T - 887189616593280) + 35782386379740) +
    N*(D*(D*T*(3141461550427200*T - 743862799920240) + T*(T*(3207208289725440 -
    11642083233580800*T) - 317195167849560) + 36062132883420) + N*(D*(D*T^2*(218339120039040*T -
    2945378843807400) + T*(T*(T*(13926407552497440*T - 4194118227499200) + 2522216608302300) -
    38671564743000)) + T*(T*(T*(5817880495627200 - 11611508985776700*T) - 661462503115050) +
    39329214602300) + 6254325855020) + T*(T*(6424943057933400*T - 2398810755781440) +
    146967100937930) - 10954988373350) + T*(288425789411760 - 734209571195100*T) +
    a*(D*(D*(121344008385600*T + 232485909135480) + T*(2658701107782720 - 8239077955508400*T) +
    19659601421460) + N*(D*(D*T*(3348774251222400*T - 2945378843807400) + T*(T*(8623534219700400*T
    - 5121974942884800) + 1830701915160300) - 36677527191900) + T*(T*(2393339001253200 -
    7077055374288900*T) - 190622944696275) + 7310344290200) + T*(2707235771139900*T -
    939709830018960) + a*(D*(D*(610705883347560 - 1121170580449920*T) + T*(10476993864617280*T -
    2843009576447040) - 261331438668300) + T*(976926060910800 - 2990944586890260*T))))

def bP16 (a N T D : Band) : Band :=
  D*(D*(-69072449846400*T - 4109056431480) + T*(92019471223680 - 113377410946800*T) +
    1625023780380) + N*(D*(D*T*(423753695164800*T - 44093122393320) + T*(T*(849969041922000*T -
    919477670791680) + 77142697058700) - 5512560522840) + N*(D*(D*T^2*(232485909135480 -
    555485905054080*T) + T*(T*(T*(2923803026464320 - 2615030126588880*T) - 547201378252620) +
    36062132883420)) + N*(D*(D*T^3*(610705883347560 - 416013715877760*T) +
    T^2*(T*(T*(2747040126470640*T - 3152295148242240) + 228113813300100) - 36677527191900)) +
    T*(T*(T*(T*(1640123786901600 - 1479460049727660*T) - 190622944696275) + 25293645351100) +
    6254325855020)) + T*(T*(T*(1411677596429100*T - 1238444422094880) + 157942207079930) -
    18681005808150) - 2161498669840) + T*(T*(300669980410800 - 415683668099700*T) - 21768502399735)
    + 1696852316950) + T*(50130260680500*T - 27912173168880) + a*(D*(D*(-158035171694400*T -
    44093122393320) + T*(2321736337720800*T - 887189616593280) + 35782386379740) +
    N*(D*(D*T*(3141461550427200*T - 743862799920240) + T*(T*(3207208289725440 -
    11642083233580800*T) - 317195167849560) + 36062132883420) + N*(D*(D*T^2*(218339120039040*T -
    2945378843807400) + T*(T*(T*(13926407552497440*T - 4194118227499200) + 2522216608302300) -
    38671564743000)) + T*(T*(T*(5817880495627200 - 11611508985776700*T) - 661462503115050) +
    39329214602300) + 6254325855020) + T*(T*(6424943057933400*T - 2398810755781440) +
    146967100937930) - 10954988373350) + T*(288425789411760 - 734209571195100*T) +
    a*(D*(D*(121344008385600*T + 232485909135480) + T*(2658701107782720 - 8239077955508400*T) +
    19659601421460) + N*(D*(D*T*(3348774251222400*T - 2945378843807400) + T*(T*(8623534219700400*T
    - 5121974942884800) + 1830701915160300) - 36677527191900) + T*(T*(2393339001253200 -
    7077055374288900*T) - 190622944696275) + 7310344290200) + T*(2707235771139900*T -
    939709830018960) + a*(D*(D*(610705883347560 - 1121170580449920*T) + T*(10476993864617280*T -
    2843009576447040) - 261331438668300) + T*(976926060910800 - 2990944586890260*T))))

theorem nearP16 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP16 a₀ N₀ T₀ D₀).contains (P16 a N T D) := by
  unfold bP16 P16
  exact (Band.add (Band.add (Band.add (Band.mul hD (Band.add (Band.add (Band.mul hD (Band.sub (Band.mul
      (Band.negative (Band.num 69072449846400)) hT) (Band.num 4109056431480))) (Band.mul hT (Band.sub
      (Band.num 92019471223680) (Band.mul (Band.num 113377410946800) hT)))) (Band.num
      1625023780380))) (Band.mul hN (Band.add (Band.add (Band.add (Band.mul hD (Band.sub (Band.add
      (Band.mul (Band.mul hD hT) (Band.sub (Band.mul (Band.num 423753695164800) hT) (Band.num
      44093122393320))) (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.num
      849969041922000) hT) (Band.num 919477670791680))) (Band.num 77142697058700)))) (Band.num
      5512560522840))) (Band.mul hN (Band.sub (Band.add (Band.add (Band.mul hD (Band.add (Band.mul
      (Band.mul hD (Band.pow hT 2)) (Band.sub (Band.num 232485909135480) (Band.mul (Band.num
      555485905054080) hT))) (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul hT (Band.sub
      (Band.num 2923803026464320) (Band.mul (Band.num 2615030126588880) hT))) (Band.num
      547201378252620))) (Band.num 36062132883420))))) (Band.mul hN (Band.add (Band.mul hD (Band.add
      (Band.mul (Band.mul hD (Band.pow hT 3)) (Band.sub (Band.num 610705883347560) (Band.mul
      (Band.num 416013715877760) hT))) (Band.mul (Band.pow hT 2) (Band.sub (Band.mul hT (Band.add
      (Band.mul hT (Band.sub (Band.mul (Band.num 2747040126470640) hT) (Band.num 3152295148242240)))
      (Band.num 228113813300100))) (Band.num 36677527191900))))) (Band.mul hT (Band.add (Band.mul hT
      (Band.add (Band.mul hT (Band.sub (Band.mul hT (Band.sub (Band.num 1640123786901600) (Band.mul
      (Band.num 1479460049727660) hT))) (Band.num 190622944696275))) (Band.num 25293645351100)))
      (Band.num 6254325855020)))))) (Band.mul hT (Band.sub (Band.mul hT (Band.add (Band.mul hT
      (Band.sub (Band.mul (Band.num 1411677596429100) hT) (Band.num 1238444422094880))) (Band.num
      157942207079930))) (Band.num 18681005808150)))) (Band.num 2161498669840)))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.sub (Band.num 300669980410800) (Band.mul (Band.num
      415683668099700) hT))) (Band.num 21768502399735)))) (Band.num 1696852316950)))) (Band.mul hT
      (Band.sub (Band.mul (Band.num 50130260680500) hT) (Band.num 27912173168880)))) (Band.mul ha
      (Band.add (Band.add (Band.add (Band.mul hD (Band.add (Band.add (Band.mul hD (Band.sub (Band.mul
      (Band.negative (Band.num 158035171694400)) hT) (Band.num 44093122393320))) (Band.mul hT
      (Band.sub (Band.mul (Band.num 2321736337720800) hT) (Band.num 887189616593280)))) (Band.num
      35782386379740))) (Band.mul hN (Band.sub (Band.add (Band.add (Band.mul hD (Band.add (Band.add
      (Band.mul (Band.mul hD hT) (Band.sub (Band.mul (Band.num 3141461550427200) hT) (Band.num
      743862799920240))) (Band.mul hT (Band.sub (Band.mul hT (Band.sub (Band.num 3207208289725440)
      (Band.mul (Band.num 11642083233580800) hT))) (Band.num 317195167849560)))) (Band.num
      36062132883420))) (Band.mul hN (Band.add (Band.add (Band.mul hD (Band.add (Band.mul (Band.mul
      hD (Band.pow hT 2)) (Band.sub (Band.mul (Band.num 218339120039040) hT) (Band.num
      2945378843807400))) (Band.mul hT (Band.sub (Band.mul hT (Band.add (Band.mul hT (Band.sub
      (Band.mul (Band.num 13926407552497440) hT) (Band.num 4194118227499200))) (Band.num
      2522216608302300))) (Band.num 38671564743000))))) (Band.mul hT (Band.add (Band.mul hT (Band.sub
      (Band.mul hT (Band.sub (Band.num 5817880495627200) (Band.mul (Band.num 11611508985776700) hT)))
      (Band.num 661462503115050))) (Band.num 39329214602300)))) (Band.num 6254325855020)))) (Band.mul
      hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.num 6424943057933400) hT) (Band.num
      2398810755781440))) (Band.num 146967100937930)))) (Band.num 10954988373350)))) (Band.mul hT
      (Band.sub (Band.num 288425789411760) (Band.mul (Band.num 734209571195100) hT)))) (Band.mul ha
      (Band.add (Band.add (Band.add (Band.mul hD (Band.add (Band.add (Band.mul hD (Band.add (Band.mul
      (Band.num 121344008385600) hT) (Band.num 232485909135480))) (Band.mul hT (Band.sub (Band.num
      2658701107782720) (Band.mul (Band.num 8239077955508400) hT)))) (Band.num 19659601421460)))
      (Band.mul hN (Band.add (Band.add (Band.mul hD (Band.sub (Band.add (Band.mul (Band.mul hD hT)
      (Band.sub (Band.mul (Band.num 3348774251222400) hT) (Band.num 2945378843807400))) (Band.mul hT
      (Band.add (Band.mul hT (Band.sub (Band.mul (Band.num 8623534219700400) hT) (Band.num
      5121974942884800))) (Band.num 1830701915160300)))) (Band.num 36677527191900))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.sub (Band.num 2393339001253200) (Band.mul (Band.num
      7077055374288900) hT))) (Band.num 190622944696275)))) (Band.num 7310344290200)))) (Band.mul hT
      (Band.sub (Band.mul (Band.num 2707235771139900) hT) (Band.num 939709830018960)))) (Band.mul ha
      (Band.add (Band.mul hD (Band.sub (Band.add (Band.mul hD (Band.sub (Band.num 610705883347560)
      (Band.mul (Band.num 1121170580449920) hT))) (Band.mul hT (Band.sub (Band.mul (Band.num
      10476993864617280) hT) (Band.num 2843009576447040)))) (Band.num 261331438668300))) (Band.mul hT
      (Band.sub (Band.num 976926060910800) (Band.mul (Band.num 2990944586890260) hT))))))))))

noncomputable def P17 (a N T D : ℝ) : ℝ :=
  N*a*(85287195793800 - 576167115724200*D) + N*(-1481572583290800*D + N*(-576167115724200*D*T +
    255861587381400*T) + 639653968453500)

def bP17 (a N T D : Band) : Band :=
  N*a*(85287195793800 - 576167115724200*D) + N*(-1481572583290800*D + N*(-576167115724200*D*T +
    255861587381400*T) + 639653968453500)

theorem nearP17 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP17 a₀ N₀ T₀ D₀).contains (P17 a N T D) := by
  unfold bP17 P17
  exact (Band.add (Band.mul (Band.mul hN ha) (Band.sub (Band.num 85287195793800) (Band.mul (Band.num
      576167115724200) hD))) (Band.mul hN (Band.add (Band.add (Band.mul (Band.negative (Band.num
      1481572583290800)) hD) (Band.mul hN (Band.add (Band.mul (Band.mul (Band.negative (Band.num
      576167115724200)) hD) hT) (Band.mul (Band.num 255861587381400) hT)))) (Band.num
      639653968453500))))

noncomputable def P18 (a N T D : ℝ) : ℝ :=
  N*a*(1023446349525600 - 2304668462896800*D) + N*(N*(2304668462896800*D*T - 1023446349525600*T) -
    511723174762800)

def bP18 (a N T D : Band) : Band :=
  N*a*(1023446349525600 - 2304668462896800*D) + N*(N*(2304668462896800*D*T - 1023446349525600*T) -
    511723174762800)

theorem nearP18 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP18 a₀ N₀ T₀ D₀).contains (P18 a N T D) := by
  unfold bP18 P18
  exact (Band.add (Band.mul (Band.mul hN ha) (Band.sub (Band.num 1023446349525600) (Band.mul (Band.num
      2304668462896800) hD))) (Band.mul hN (Band.sub (Band.mul hN (Band.sub (Band.mul (Band.mul
      (Band.num 2304668462896800) hD) hT) (Band.mul (Band.num 1023446349525600) hT))) (Band.num
      511723174762800))))

noncomputable def P19 (a N T D : ℝ) : ℝ :=
  N*a*(1382801077738080*D - 750527322985440) + N*(-131695340736960*D + N*(1382801077738080*D*T -
    204689269905120*T) + 102344634952560)

def bP19 (a N T D : Band) : Band :=
  N*a*(1382801077738080*D - 750527322985440) + N*(-131695340736960*D + N*(1382801077738080*D*T -
    204689269905120*T) + 102344634952560)

theorem nearP19 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP19 a₀ N₀ T₀ D₀).contains (P19 a N T D) := by
  unfold bP19 P19
  exact (Band.add (Band.mul (Band.mul hN ha) (Band.sub (Band.mul (Band.num 1382801077738080) hD)
      (Band.num 750527322985440))) (Band.mul hN (Band.add (Band.add (Band.mul (Band.negative
      (Band.num 131695340736960)) hD) (Band.mul hN (Band.sub (Band.mul (Band.mul (Band.num
      1382801077738080) hD) hT) (Band.mul (Band.num 204689269905120) hT)))) (Band.num
      102344634952560))))

end Narrow

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
