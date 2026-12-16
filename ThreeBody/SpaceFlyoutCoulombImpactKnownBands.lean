module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFilters

/-! # Integer interval estimates for the three determinant expressions. -/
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

namespace Locator
open Narrow

def bdet (k t : Band) : Band :=
  2268-450*t-50000*t^2+52500*k*t^3

theorem neardet {k t : ℝ} {k₀ t₀ : Band}
    (hk : k₀.contains k) (ht : t₀.contains t) :
    (bdet k₀ t₀).contains (det k t) := by
  unfold bdet det
  exact (Band.add (Band.sub (Band.sub (Band.num 2268) (Band.mul (Band.num 450) ht)) (Band.mul (Band.num
      50000) (Band.pow ht 2))) (Band.mul (Band.mul (Band.num 52500) hk) (Band.pow ht 3)))

def blarge (k r t : Band) : Band :=
  63-63*r-(4215+375*r)*t+(525*k*r+7575*k-7500)*t^2+4500*k*t^3

theorem nearlarge {k r t : ℝ} {k₀ r₀ t₀ : Band}
    (hk : k₀.contains k) (hr : r₀.contains r) (ht : t₀.contains t) :
    (blarge k₀ r₀ t₀).contains (large k r t) := by
  unfold blarge large
  exact (Band.add (Band.add (Band.sub (Band.sub (Band.num 63) (Band.mul (Band.num 63) hr)) (Band.mul
      (Band.add (Band.num 4215) (Band.mul (Band.num 375) hr)) ht)) (Band.mul (Band.sub (Band.add
      (Band.mul (Band.mul (Band.num 525) hk) hr) (Band.mul (Band.num 7575) hk)) (Band.num 7500))
      (Band.pow ht 2))) (Band.mul (Band.mul (Band.num 4500) hk) (Band.pow ht 3)))

def bsmall (k r t : Band) : Band :=
  2575+125*r-(525*k*r+7575*k+7500)*t+18000*k*t^2

theorem nearsmall {k r t : ℝ} {k₀ r₀ t₀ : Band}
    (hk : k₀.contains k) (hr : r₀.contains r) (ht : t₀.contains t) :
    (bsmall k₀ r₀ t₀).contains (small k r t) := by
  unfold bsmall small
  exact (Band.add (Band.sub (Band.add (Band.num 2575) (Band.mul (Band.num 125) hr)) (Band.mul (Band.add
      (Band.add (Band.mul (Band.mul (Band.num 525) hk) hr) (Band.mul (Band.num 7575) hk)) (Band.num
      7500)) ht)) (Band.mul (Band.mul (Band.num 18000) hk) (Band.pow ht 2)))

def bMean (k r t : Band) := blarge k r t/bdet k t
def bRatio (k r t : Band) := bsmall k r t/bdet k t

def bScale (k r t : Band) :=
  278784*bMean k r t*t*(4*(k*t)-3*t)^3-25*(bRatio k r t*r)^2

variable {k : ℝ} {k₀ r₀ t₀ : Band} (hk : k₀.contains k) (hr : r₀.contains r)
  (ht : t₀.contains t) (hd : 0 < (bdet k₀ t₀).lo)

include hk hr ht hd

lemma near_mean : (bMean k₀ r₀ t₀).contains (meanSq k r t) :=
  Band.div (nearlarge hk hr ht) (neardet hk ht) hd

lemma near_ratio : (bRatio k₀ r₀ t₀).contains (quotient k r t) :=
  Band.div (nearsmall hk hr ht) (neardet hk ht) hd

lemma near_scale : (bScale k₀ r₀ t₀).contains (scaleError k r t) := by
  have ha := near_mean hk hr ht hd
  have hb := near_ratio hk hr ht hd
  have hD := Band.mul hk ht
  unfold scaleError bScale
  exact (Band.sub (Band.mul (Band.mul (Band.mul (Band.num 278784) ha) ht) (Band.pow (Band.sub (Band.mul
      (Band.num 4) hD) (Band.mul (Band.num 3) ht)) 3)) (Band.mul (Band.num 25) (Band.pow (Band.mul hb
      hr) 2)))

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
