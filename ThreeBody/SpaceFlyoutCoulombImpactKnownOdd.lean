module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow2

/-! # The extra four polynomials for moving spectators -/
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

noncomputable def P12 (a N T D : ℝ) : ℝ :=
  D*(1180808370*T + 71957970) + N*(D*T*(6926682630*T - 2869428240) + N*(D*T^2*(10209604230 -
    20226283308*T) + T*(T*(10113141654*T^2 - 826816550) + 24345237)) + T*(T*(2798859420 -
    5406993690*T) - 223561590) + 7235796) + T*(575787240*T - 932953140) + a*(D*(20780047890*T -
    2869428240) + N*(D*T*(61257625380 - 202262833080*T) + T*(101131416540*T^2 - 2480449650) +
    24345237) + T*(2798859420 - 16220981070*T) + a*(D*(10209604230 - 101131416540*T) +
    50565708270*T^2))

def bP12 (a N T D : Band) : Band :=
  D*(1180808370*T + 71957970) + N*(D*T*(6926682630*T - 2869428240) + N*(D*T^2*(10209604230 -
    20226283308*T) + T*(T*(10113141654*T^2 - 826816550) + 24345237)) + T*(T*(2798859420 -
    5406993690*T) - 223561590) + 7235796) + T*(575787240*T - 932953140) + a*(D*(20780047890*T -
    2869428240) + N*(D*T*(61257625380 - 202262833080*T) + T*(101131416540*T^2 - 2480449650) +
    24345237) + T*(2798859420 - 16220981070*T) + a*(D*(10209604230 - 101131416540*T) +
    50565708270*T^2))

theorem nearP12 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP12 a₀ N₀ T₀ D₀).contains (P12 a N T D) := by
  unfold bP12 P12
  exact (Band.add (Band.add (Band.add (Band.mul hD (Band.add (Band.mul (Band.num 1180808370) hT)
      (Band.num 71957970))) (Band.mul hN (Band.add (Band.add (Band.add (Band.mul (Band.mul hD hT)
      (Band.sub (Band.mul (Band.num 6926682630) hT) (Band.num 2869428240))) (Band.mul hN (Band.add
      (Band.mul (Band.mul hD (Band.pow hT 2)) (Band.sub (Band.num 10209604230) (Band.mul (Band.num
      20226283308) hT))) (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.num
      10113141654) (Band.pow hT 2)) (Band.num 826816550))) (Band.num 24345237)))))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.sub (Band.num 2798859420) (Band.mul (Band.num 5406993690) hT)))
      (Band.num 223561590)))) (Band.num 7235796)))) (Band.mul hT (Band.sub (Band.mul (Band.num
      575787240) hT) (Band.num 932953140)))) (Band.mul ha (Band.add (Band.add (Band.add (Band.mul hD
      (Band.sub (Band.mul (Band.num 20780047890) hT) (Band.num 2869428240))) (Band.mul hN (Band.add
      (Band.add (Band.mul (Band.mul hD hT) (Band.sub (Band.num 61257625380) (Band.mul (Band.num
      202262833080) hT))) (Band.mul hT (Band.sub (Band.mul (Band.num 101131416540) (Band.pow hT 2))
      (Band.num 2480449650)))) (Band.num 24345237)))) (Band.mul hT (Band.sub (Band.num 2798859420)
      (Band.mul (Band.num 16220981070) hT)))) (Band.mul ha (Band.add (Band.mul hD (Band.sub (Band.num
      10209604230) (Band.mul (Band.num 101131416540) hT))) (Band.mul (Band.num 50565708270) (Band.pow
      hT 2)))))))

noncomputable def P13 (a N T D : ℝ) : ℝ :=
  1388162160*D*T + N*(D*T*(2677169880 - 11659660740*T) + N*(D*T^2*(16193722860*T - 4173500520) +
    T*(T*(T*(-1618020180*T - 9329531400) + 1199419200) - 35403832)) + T*(T*(1942525620*T +
    3109843800) - 239883840)) - 694081080*T^2 + a*(D*(11659660740*T - 2677169880) +
    N*(32387445720*D*T^2 + T*(-3236040360*T^2 - 1199419200) + 35403832) + T*(-1942525620*T -
    3109843800) + a*(D*(4173500520 - 48581168580*T) + T*(4854060540*T + 9329531400)))

def bP13 (a N T D : Band) : Band :=
  1388162160*D*T + N*(D*T*(2677169880 - 11659660740*T) + N*(D*T^2*(16193722860*T - 4173500520) +
    T*(T*(T*(-1618020180*T - 9329531400) + 1199419200) - 35403832)) + T*(T*(1942525620*T +
    3109843800) - 239883840)) - 694081080*T^2 + a*(D*(11659660740*T - 2677169880) +
    N*(32387445720*D*T^2 + T*(-3236040360*T^2 - 1199419200) + 35403832) + T*(-1942525620*T -
    3109843800) + a*(D*(4173500520 - 48581168580*T) + T*(4854060540*T + 9329531400)))

theorem nearP13 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP13 a₀ N₀ T₀ D₀).contains (P13 a N T D) := by
  unfold bP13 P13
  exact (Band.add (Band.sub (Band.add (Band.mul (Band.mul (Band.num 1388162160) hD) hT) (Band.mul hN
      (Band.add (Band.add (Band.mul (Band.mul hD hT) (Band.sub (Band.num 2677169880) (Band.mul
      (Band.num 11659660740) hT))) (Band.mul hN (Band.add (Band.mul (Band.mul hD (Band.pow hT 2))
      (Band.sub (Band.mul (Band.num 16193722860) hT) (Band.num 4173500520))) (Band.mul hT (Band.sub
      (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.negative (Band.num 1618020180))
      hT) (Band.num 9329531400))) (Band.num 1199419200))) (Band.num 35403832)))))) (Band.mul hT
      (Band.sub (Band.mul hT (Band.add (Band.mul (Band.num 1942525620) hT) (Band.num 3109843800)))
      (Band.num 239883840)))))) (Band.mul (Band.num 694081080) (Band.pow hT 2))) (Band.mul ha
      (Band.add (Band.add (Band.add (Band.mul hD (Band.sub (Band.mul (Band.num 11659660740) hT)
      (Band.num 2677169880))) (Band.mul hN (Band.add (Band.add (Band.mul (Band.mul (Band.num
      32387445720) hD) (Band.pow hT 2)) (Band.mul hT (Band.sub (Band.mul (Band.negative (Band.num
      3236040360)) (Band.pow hT 2)) (Band.num 1199419200)))) (Band.num 35403832)))) (Band.mul hT
      (Band.sub (Band.mul (Band.negative (Band.num 1942525620)) hT) (Band.num 3109843800))))
      (Band.mul ha (Band.add (Band.mul hD (Band.sub (Band.num 4173500520) (Band.mul (Band.num
      48581168580) hT))) (Band.mul hT (Band.add (Band.mul (Band.num 4854060540) hT) (Band.num
      9329531400))))))))

noncomputable def P14 (N : ℝ) : ℝ :=
  1425345075*N

def bP14 (N : Band) : Band :=
  1425345075*N

theorem nearP14 {N : ℝ} {N₀ : Band}
    (hN : N₀.contains N) :
    (bP14 N₀).contains (P14 N) := by
  unfold bP14 P14
  exact (Band.mul (Band.num 1425345075) hN)

noncomputable def P15 (N : ℝ) : ℝ :=
  3420828180*N

def bP15 (N : Band) : Band :=
  3420828180*N

theorem nearP15 {N : ℝ} {N₀ : Band}
    (hN : N₀.contains N) :
    (bP15 N₀).contains (P15 N) := by
  unfold bP15 P15
  exact (Band.mul (Band.num 3420828180) hN)

end Narrow

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
