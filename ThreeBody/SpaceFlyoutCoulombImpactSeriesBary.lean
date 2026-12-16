module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesCentral

/-! # Affine interpolation of the two exterior sides -/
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
/-- Two roots of t² + shift · t − mix = 0 index the two exterior sides.
Use the affine remainder at those roots, keeping the two force scales
independent of the asymmetry and the common size of the pair. -/
def Constants.shift (m : Constants) := (m.b-m.c)*m.k
def Constants.mix (m : Constants) := m.b*m.c*m.k^2
def Constants.pressure (m : Constants) := m.h*m.k

namespace Rows
variable (v₀ : Rows) (m : Constants)

def sqMean (n : ℕ) := v₀.c n+m.mix*offset 4 v₀.a n
def sqDiff (n : ℕ) := 2*offset 2 v₀.b n-m.shift*offset 4 v₀.a n
def mean (n : ℕ) := m.b*v₀.q n+m.c*v₀.s n
def drift (n : ℕ) := (v₀.q n-v₀.s n)/m.k

lemma interpolate (t : ℝ) (ht : t^2=m.mix-m.shift*t) (n : ℕ) :
    v₀.side t n=v₀.sqMean m n+t*v₀.sqDiff m n := by
  rw [side,sqMean,sqDiff,ht]
  ring

end Rows

structure Reduced (m : Constants) (o : Initial) (v₀ : Rows) : Prop
    extends Orbit m o v₀ where
  split : m.b+m.c=1
  nz : m.k≠0

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

lemma mean₀ : v₀.mean m 0=1 := by
  rw [Rows.mean,l.first.initial,l.second.initial,mul_one,mul_one,l.split]

lemma drift₀ : v₀.drift m 0=0 := by
  rw [Rows.drift,l.first.initial,l.second.initial,sub_self,zero_div]

lemma left_eq (n : ℕ) : v₀.q n=v₀.mean m n+(m.c*m.k)*v₀.drift m n := by
  rw [Rows.mean,Rows.drift, mul_assoc, mul_div_cancel₀ _ l.nz]
  linear_combination -(v₀.q n)*l.split

lemma right_eq (n : ℕ) : v₀.s n=v₀.mean m n+(-m.b*m.k)*v₀.drift m n := by
  rw [Rows.mean,Rows.drift,mul_assoc,mul_div_cancel₀ _ l.nz]
  linear_combination -(v₀.s n)*l.split

lemma cross_eq (n : ℕ) :
    m.b*v₀.s n+m.c*v₀.q n=v₀.mean m n-m.shift*v₀.drift m n := by
  rw [Rows.mean,Rows.drift,Constants.shift,mul_assoc,mul_div_cancel₀ _ l.nz]
  ring

end Reduced

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
