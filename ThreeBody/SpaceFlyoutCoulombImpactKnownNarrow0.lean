module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownCheck

/-! # Narrow chart coefficient enclosures, group 1 -/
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

noncomputable def P3 (a N T D : ℝ) : ℝ :=
  D*(-1464120*T - 44982) + N*(D*T*(2969400*T - 1095444) + N*(D*T^2*(1834560*T - 3100230) +
    T*(T*(T*(11589480 - 8965530*T) - 379750) - 257055)) + T*(T*(4953900*T - 6181056) + 227850) +
    113460) + T*(772632 - 233730*T) + a*(D*(28224000*T - 1095444) + N*(D*T*(27756540 - 78233400*T)
    + T*(T*(6923700*T + 23178960) - 1139250) - 257055) + T*(-4454100*T - 6181056) +
    a*(D*(-23020200*T - 3100230) + T*(11589480 - 12634650*T)))

def bP3 (a N T D : Band) : Band :=
  D*(-1464120*T - 44982) + N*(D*T*(2969400*T - 1095444) + N*(D*T^2*(1834560*T - 3100230) +
    T*(T*(T*(11589480 - 8965530*T) - 379750) - 257055)) + T*(T*(4953900*T - 6181056) + 227850) +
    113460) + T*(772632 - 233730*T) + a*(D*(28224000*T - 1095444) + N*(D*T*(27756540 - 78233400*T)
    + T*(T*(6923700*T + 23178960) - 1139250) - 257055) + T*(-4454100*T - 6181056) +
    a*(D*(-23020200*T - 3100230) + T*(11589480 - 12634650*T)))

theorem nearP3 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP3 a₀ N₀ T₀ D₀).contains (P3 a N T D) := by
  unfold bP3 P3
  exact (Band.add (Band.add (Band.add (Band.mul hD (Band.sub (Band.mul (Band.negative (Band.num 1464120))
      hT) (Band.num 44982))) (Band.mul hN (Band.add (Band.add (Band.add (Band.mul (Band.mul hD hT)
      (Band.sub (Band.mul (Band.num 2969400) hT) (Band.num 1095444))) (Band.mul hN (Band.add
      (Band.mul (Band.mul hD (Band.pow hT 2)) (Band.sub (Band.mul (Band.num 1834560) hT) (Band.num
      3100230))) (Band.mul hT (Band.sub (Band.mul hT (Band.sub (Band.mul hT (Band.sub (Band.num
      11589480) (Band.mul (Band.num 8965530) hT))) (Band.num 379750))) (Band.num 257055))))))
      (Band.mul hT (Band.add (Band.mul hT (Band.sub (Band.mul (Band.num 4953900) hT) (Band.num
      6181056))) (Band.num 227850)))) (Band.num 113460)))) (Band.mul hT (Band.sub (Band.num 772632)
      (Band.mul (Band.num 233730) hT)))) (Band.mul ha (Band.add (Band.add (Band.add (Band.mul hD
      (Band.sub (Band.mul (Band.num 28224000) hT) (Band.num 1095444))) (Band.mul hN (Band.sub
      (Band.add (Band.mul (Band.mul hD hT) (Band.sub (Band.num 27756540) (Band.mul (Band.num
      78233400) hT))) (Band.mul hT (Band.sub (Band.mul hT (Band.add (Band.mul (Band.num 6923700) hT)
      (Band.num 23178960))) (Band.num 1139250)))) (Band.num 257055)))) (Band.mul hT (Band.sub
      (Band.mul (Band.negative (Band.num 4454100)) hT) (Band.num 6181056)))) (Band.mul ha (Band.add
      (Band.mul hD (Band.sub (Band.mul (Band.negative (Band.num 23020200)) hT) (Band.num 3100230)))
      (Band.mul hT (Band.sub (Band.num 11589480) (Band.mul (Band.num 12634650) hT))))))))

noncomputable def P4 (a N T : ℝ) : ℝ :=
  N*T*(15876 - 25900*T) + 1680*T + a*(15876 - 77700*T) - 276

def bP4 (a N T : Band) : Band :=
  N*T*(15876 - 25900*T) + 1680*T + a*(15876 - 77700*T) - 276

theorem nearP4 {a N T : ℝ} {a₀ N₀ T₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) :
    (bP4 a₀ N₀ T₀).contains (P4 a N T) := by
  unfold bP4 P4
  exact (Band.sub (Band.add (Band.add (Band.mul (Band.mul hN hT) (Band.sub (Band.num 15876) (Band.mul
      (Band.num 25900) hT))) (Band.mul (Band.num 1680) hT)) (Band.mul ha (Band.sub (Band.num 15876)
      (Band.mul (Band.num 77700) hT)))) (Band.num 276))

noncomputable def P5 (a N T : ℝ) : ℝ :=
  N*T*(23100*T - 10032) - 4620*T + a*(10032 - 23100*T)

def bP5 (a N T : Band) : Band :=
  N*T*(23100*T - 10032) - 4620*T + a*(10032 - 23100*T)

theorem nearP5 {a N T : ℝ} {a₀ N₀ T₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) :
    (bP5 a₀ N₀ T₀).contains (P5 a N T) := by
  unfold bP5 P5
  exact (Band.add (Band.sub (Band.mul (Band.mul hN hT) (Band.sub (Band.mul (Band.num 23100) hT) (Band.num
      10032))) (Band.mul (Band.num 4620) hT)) (Band.mul ha (Band.sub (Band.num 10032) (Band.mul
      (Band.num 23100) hT))))

noncomputable def P6 (a N T D : ℝ) : ℝ :=
  5670*D + N*(6615*D*T - 2250*T) + a*(6615*D - 750) - 2250

def bP6 (a N T D : Band) : Band :=
  5670*D + N*(6615*D*T - 2250*T) + a*(6615*D - 750) - 2250

theorem nearP6 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP6 a₀ N₀ T₀ D₀).contains (P6 a N T D) := by
  unfold bP6 P6
  exact (Band.sub (Band.add (Band.add (Band.mul (Band.num 5670) hD) (Band.mul hN (Band.sub (Band.mul
      (Band.mul (Band.num 6615) hD) hT) (Band.mul (Band.num 2250) hT)))) (Band.mul ha (Band.sub
      (Band.mul (Band.num 6615) hD) (Band.num 750)))) (Band.num 2250))

noncomputable def P7 (a N T D : ℝ) : ℝ :=
  N*(-13230*D*T + 4500*T) + a*(13230*D - 4500) + 900

def bP7 (a N T D : Band) : Band :=
  N*(-13230*D*T + 4500*T) + a*(13230*D - 4500) + 900

theorem nearP7 {a N T D : ℝ} {a₀ N₀ T₀ D₀ : Band}
    (ha : a₀.contains a) (hN : N₀.contains N) (hT : T₀.contains T) (hD : D₀.contains D) :
    (bP7 a₀ N₀ T₀ D₀).contains (P7 a N T D) := by
  unfold bP7 P7
  exact (Band.add (Band.add (Band.mul hN (Band.add (Band.mul (Band.mul (Band.negative (Band.num 13230))
      hD) hT) (Band.mul (Band.num 4500) hT))) (Band.mul ha (Band.sub (Band.mul (Band.num 13230) hD)
      (Band.num 4500)))) (Band.num 900))

end Narrow

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
