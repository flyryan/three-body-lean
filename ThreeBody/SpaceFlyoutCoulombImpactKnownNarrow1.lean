module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow0

/-! # Narrow chart coefficient enclosures, group 2 -/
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

noncomputable def P8 (a N T D : ℝ) : ℝ :=
  D*(T*(4085553654000*T + 266330298780) + 4326098868) + N*(D*T*(T*(5860382100300 -
    21313482372000*T) + 212558382036) + N*(D*T^2*(T*(21302027838000*T - 8349437891340) +
    2908922250780) + N*(D*T^3*(T*(16323639696000*T - 31957670007900) + 7388747156700) +
    T^2*(T*(T*(T*(124488912611700 - 79773941110500*T) - 34217338264200) + 947268533250) +
    212160651300)) + T*(T*(T*(T*(69096922303500*T - 98282303044380) + 20564436339720) -
    1518085325250) + 180967621770)) + T*(T*(T*(24203301349500 - 15903304735500*T) - 3040976929536)
    + 127372494600) - 2185989390) + T*(T*(652211878500*T - 2133512215380) - 74307109968) +
    a*(D*(153134117136000*D*T + T*(-87760305360000*T - 62997847321500) + 212558382036) +
    N*(D*(-918804702816000*D*T^2 + T*(T*(696368178324000*T + 674389971801000) + 7505374622760)) +
    N*(D*(1010685173097600*D*T^3 + T^2*(T*(-1072085314154400*T - 601840859337900) -
    139131776857500)) + T*(T*(T*(T*(247231395765900*T + 262681209308700) + 187208363160000) +
    3112952148000) - 18340675257600)) + T*(T*(T*(-74380016529000*T - 340225592452200) -
    55139705744760) - 1972223390250) + 180967621770) + T*(T*(47061247041900 - 23890055962500*T) -
    1246949239536) + a*(D*(-918804702816000*D*T + T*(801228245454000*T + 187811495972100) +
    2908922250780) + N*(D*(3368950576992000*D*T^2 + T*(T*(-3709648044648000*T - 1200661080664500) -
    139131776857500)) + T*(T*(T*(1488887495140500*T + 478911667279500) + 167419623735000) +
    2616431604750) + 212160651300) + T*(T*(-67232155126500*T - 190972730648700) + 13616642304720) +
    a*(D*(1010685173097600*D*T + T*(-1039438034762400*T - 165713037480900) + 7388747156700) +
    T*(T*(87683513544900*T + 236110869785700) - 27621091789200))))

def bP8 (a N T D : Band) : Band :=
  D*(T*(4085553654000*T + 266330298780) + 4326098868) + N*(D*T*(T*(5860382100300 -
    21313482372000*T) + 212558382036) + N*(D*T^2*(T*(21302027838000*T - 8349437891340) +
    2908922250780) + N*(D*T^3*(T*(16323639696000*T - 31957670007900) + 7388747156700) +
    T^2*(T*(T*(T*(124488912611700 - 79773941110500*T) - 34217338264200) + 947268533250) +
    212160651300)) + T*(T*(T*(T*(69096922303500*T - 98282303044380) + 20564436339720) -
    1518085325250) + 180967621770)) + T*(T*(T*(24203301349500 - 15903304735500*T) - 3040976929536)
    + 127372494600) - 2185989390) + T*(T*(652211878500*T - 2133512215380) - 74307109968) +
    a*(D*(153134117136000*D*T + T*(-87760305360000*T - 62997847321500) + 212558382036) +
    N*(D*(-918804702816000*D*T^2 + T*(T*(696368178324000*T + 674389971801000) + 7505374622760)) +
    N*(D*(1010685173097600*D*T^3 + T^2*(T*(-1072085314154400*T - 601840859337900) -
    139131776857500)) + T*(T*(T*(T*(247231395765900*T + 262681209308700) + 187208363160000) +
    3112952148000) - 18340675257600)) + T*(T*(T*(-74380016529000*T - 340225592452200) -
    55139705744760) - 1972223390250) + 180967621770) + T*(T*(47061247041900 - 23890055962500*T) -
    1246949239536) + a*(D*(-918804702816000*D*T + T*(801228245454000*T + 187811495972100) +
    2908922250780) + N*(D*(3368950576992000*D*T^2 + T*(T*(-3709648044648000*T - 1200661080664500) -
    139131776857500)) + T*(T*(T*(1488887495140500*T + 478911667279500) + 167419623735000) +
    2616431604750) + 212160651300) + T*(T*(-67232155126500*T - 190972730648700) + 13616642304720) +
    a*(D*(1010685173097600*D*T + T*(-1039438034762400*T - 165713037480900) + 7388747156700) +
    T*(T*(87683513544900*T + 236110869785700) - 27621091789200))))

theorem nearP8 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP8 a₀ N₀ T₀ D₀).contains (P8 a N T D) := by
  unfold bP8 P8
  exact (Band.add (Band.add (Band.add (Band.mul hD (Band.add (Band.mul hT (Band.add (Band.mul (Band.num
      4085553654000) hT) (Band.num 266330298780))) (Band.num 4326098868))) (Band.mul hN (Band.sub
      (Band.add (Band.add (Band.mul (Band.mul hD hT) (Band.add (Band.mul hT (Band.sub (Band.num
      5860382100300) (Band.mul (Band.num 21313482372000) hT))) (Band.num 212558382036))) (Band.mul hN
      (Band.add (Band.add (Band.mul (Band.mul hD (Band.pow hT 2)) (Band.add (Band.mul hT (Band.sub
      (Band.mul (Band.num 21302027838000) hT) (Band.num 8349437891340))) (Band.num 2908922250780)))
      (Band.mul hN (Band.add (Band.mul (Band.mul hD (Band.pow hT 3)) (Band.add (Band.mul hT (Band.sub
      (Band.mul (Band.num 16323639696000) hT) (Band.num 31957670007900))) (Band.num 7388747156700)))
      (Band.mul (Band.pow hT 2) (Band.add (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul hT
      (Band.sub (Band.num 124488912611700) (Band.mul (Band.num 79773941110500) hT))) (Band.num
      34217338264200))) (Band.num 947268533250))) (Band.num 212160651300)))))) (Band.mul hT (Band.add
      (Band.mul hT (Band.sub (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.num
      69096922303500) hT) (Band.num 98282303044380))) (Band.num 20564436339720))) (Band.num
      1518085325250))) (Band.num 180967621770)))))) (Band.mul hT (Band.add (Band.mul hT (Band.sub
      (Band.mul hT (Band.sub (Band.num 24203301349500) (Band.mul (Band.num 15903304735500) hT)))
      (Band.num 3040976929536))) (Band.num 127372494600)))) (Band.num 2185989390)))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.sub (Band.mul (Band.num 652211878500) hT) (Band.num
      2133512215380))) (Band.num 74307109968)))) (Band.mul ha (Band.add (Band.add (Band.add (Band.mul
      hD (Band.add (Band.add (Band.mul (Band.mul (Band.num 153134117136000) hD) hT) (Band.mul hT
      (Band.sub (Band.mul (Band.negative (Band.num 87760305360000)) hT) (Band.num 62997847321500))))
      (Band.num 212558382036))) (Band.mul hN (Band.add (Band.add (Band.add (Band.mul hD (Band.add
      (Band.mul (Band.mul (Band.negative (Band.num 918804702816000)) hD) (Band.pow hT 2)) (Band.mul
      hT (Band.add (Band.mul hT (Band.add (Band.mul (Band.num 696368178324000) hT) (Band.num
      674389971801000))) (Band.num 7505374622760))))) (Band.mul hN (Band.add (Band.mul hD (Band.add
      (Band.mul (Band.mul (Band.num 1010685173097600) hD) (Band.pow hT 3)) (Band.mul (Band.pow hT 2)
      (Band.sub (Band.mul hT (Band.sub (Band.mul (Band.negative (Band.num 1072085314154400)) hT)
      (Band.num 601840859337900))) (Band.num 139131776857500))))) (Band.mul hT (Band.sub (Band.mul hT
      (Band.add (Band.mul hT (Band.add (Band.mul hT (Band.add (Band.mul (Band.num 247231395765900)
      hT) (Band.num 262681209308700))) (Band.num 187208363160000))) (Band.num 3112952148000)))
      (Band.num 18340675257600)))))) (Band.mul hT (Band.sub (Band.mul hT (Band.sub (Band.mul hT
      (Band.sub (Band.mul (Band.negative (Band.num 74380016529000)) hT) (Band.num 340225592452200)))
      (Band.num 55139705744760))) (Band.num 1972223390250)))) (Band.num 180967621770)))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.sub (Band.num 47061247041900) (Band.mul (Band.num 23890055962500)
      hT))) (Band.num 1246949239536)))) (Band.mul ha (Band.add (Band.add (Band.add (Band.mul hD
      (Band.add (Band.add (Band.mul (Band.mul (Band.negative (Band.num 918804702816000)) hD) hT)
      (Band.mul hT (Band.add (Band.mul (Band.num 801228245454000) hT) (Band.num 187811495972100))))
      (Band.num 2908922250780))) (Band.mul hN (Band.add (Band.add (Band.mul hD (Band.add (Band.mul
      (Band.mul (Band.num 3368950576992000) hD) (Band.pow hT 2)) (Band.mul hT (Band.sub (Band.mul hT
      (Band.sub (Band.mul (Band.negative (Band.num 3709648044648000)) hT) (Band.num
      1200661080664500))) (Band.num 139131776857500))))) (Band.mul hT (Band.add (Band.mul hT
      (Band.add (Band.mul hT (Band.add (Band.mul (Band.num 1488887495140500) hT) (Band.num
      478911667279500))) (Band.num 167419623735000))) (Band.num 2616431604750)))) (Band.num
      212160651300)))) (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.negative
      (Band.num 67232155126500)) hT) (Band.num 190972730648700))) (Band.num 13616642304720))))
      (Band.mul ha (Band.add (Band.mul hD (Band.add (Band.add (Band.mul (Band.mul (Band.num
      1010685173097600) hD) hT) (Band.mul hT (Band.sub (Band.mul (Band.negative (Band.num
      1039438034762400)) hT) (Band.num 165713037480900)))) (Band.num 7388747156700))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.add (Band.mul (Band.num 87683513544900) hT) (Band.num
      236110869785700))) (Band.num 27621091789200))))))))))

noncomputable def P9 (a N T : ℝ) : ℝ :=
  N*a*(742427014329000*T - 167353713727200) + N*(N*T*(247475671443000*T - 167353713727200) -
    26661743608500*T + 3746316794220)

def bP9 (a N T : Band) : Band :=
  N*a*(742427014329000*T - 167353713727200) + N*(N*T*(247475671443000*T - 167353713727200) -
    26661743608500*T + 3746316794220)

theorem nearP9 {a N T : ℝ} {a₀ N₀ T₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) :
    (bP9 a₀ N₀ T₀).contains (P9 a N T) := by
  unfold bP9 P9
  exact (Band.add (Band.mul (Band.mul hN ha) (Band.sub (Band.mul (Band.num 742427014329000) hT) (Band.num
      167353713727200))) (Band.mul hN (Band.add (Band.sub (Band.mul (Band.mul hN hT) (Band.sub
      (Band.mul (Band.num 247475671443000) hT) (Band.num 167353713727200))) (Band.mul (Band.num
      26661743608500) hT)) (Band.num 3746316794220))))

noncomputable def P10 (a N T : ℝ) : ℝ :=
  N*a*(180479495196000*T - 94615008087600) + N*(N*T*(94615008087600 - 180479495196000*T) +
    90239747598000*T)

def bP10 (a N T : Band) : Band :=
  N*a*(180479495196000*T - 94615008087600) + N*(N*T*(94615008087600 - 180479495196000*T) +
    90239747598000*T)

theorem nearP10 {a N T : ℝ} {a₀ N₀ T₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) :
    (bP10 a₀ N₀ T₀).contains (P10 a N T) := by
  unfold bP10 P10
  exact (Band.add (Band.mul (Band.mul hN ha) (Band.sub (Band.mul (Band.num 180479495196000) hT) (Band.num
      94615008087600))) (Band.mul hN (Band.add (Band.mul (Band.mul hN hT) (Band.sub (Band.num
      94615008087600) (Band.mul (Band.num 180479495196000) hT))) (Band.mul (Band.num 90239747598000)
      hT))))

noncomputable def P11 (a N T : ℝ) : ℝ :=
  N*a*(14617347544800*T + 25674824054880) + N*(N*T*(25674824054880 - 115447214282400*T) +
    7905300202800*T + 272459403216)

def bP11 (a N T : Band) : Band :=
  N*a*(14617347544800*T + 25674824054880) + N*(N*T*(25674824054880 - 115447214282400*T) +
    7905300202800*T + 272459403216)

theorem nearP11 {a N T : ℝ} {a₀ N₀ T₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) :
    (bP11 a₀ N₀ T₀).contains (P11 a N T) := by
  unfold bP11 P11
  exact (Band.add (Band.mul (Band.mul hN ha) (Band.add (Band.mul (Band.num 14617347544800) hT) (Band.num
      25674824054880))) (Band.mul hN (Band.add (Band.add (Band.mul (Band.mul hN hT) (Band.sub
      (Band.num 25674824054880) (Band.mul (Band.num 115447214282400) hT))) (Band.mul (Band.num
      7905300202800) hT)) (Band.num 272459403216))))

end Narrow

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
