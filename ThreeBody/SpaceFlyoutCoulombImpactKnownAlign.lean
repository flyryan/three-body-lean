module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownDrift

/-! # Separating the two signed Jacobi velocity and Gram conditions. -/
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
namespace Resolution

namespace Locator

def surplus (i : Data) := i.V-i.p^2
def remainder (i : Data) := (1-i.z^2)*surplus i-(i.y-i.p*i.z)^2

variable {d₀ : Frame} {k : ℝ} {b : ℝ}

lemma pair_test (j : d₀.Valid) (ha : d₀.sqU+d₀.sqV<1/36) (hs : s^2=1) :
    let i := (d₀.move b).atSign s
    Lift.Possible i ↔ 0≤surplus i ∧ 0≤remainder i := by
  intro i
  have hc : i.z^2≤1 := Frame.Valid.cos_bound ha hs
  refine ⟨fun h => ⟨sub_nonneg.mpr h.speed,sub_nonneg.mpr h.gram⟩,fun h =>
    ⟨j.size,j.cusp_pos,j.single,j.full,?_,j.mass_identity,hc,
      sub_nonneg.mp h.1,sub_nonneg.mp h.2⟩⟩
  change d₀.size*d₀.whole*d₀.mixing=d₀.cusp*d₀.singleMass
  unfold Frame.whole Frame.cusp
  ring

namespace Ledger
variable (l : Ledger d₀ k r t) (j : d₀.Valid)
include l j

lemma strain_eq : d₀.bill*quotient k r t=strain k r t*(d₀.u*d₀.v) := by
  have he : d₀.v^2=t*quotient k r t := l.spread.trans (square _ _ _)
  have ha := j.plus
  have hv := j.vne
  unfold Frame.bill Frame.mixing Frame.tau strain
  rw [l.skew,l.mix,←l.ratio]
  field_simp
  linear_combination -d₀.G*d₀.u*(k*t-t)*he

variable (j₀ : Room k r t) (hk : 0<k)
include j₀ hk

lemma change_speed (b s : ℝ) :
    (quotient k r t*d₀.tau) * surplus ((d₀.move b).atSign s) =
    slack k r t (d₀.tau*b^2)-s*(d₀.bill*quotient k r t) := by
  change quotient k r t*d₀.tau*((d₀.move b).L/d₀.tau-s*d₀.G*d₀.mixing*d₀.A-b^2)=_
  rw [slack,←l.velocity,←l.tilt j₀ hk]
  simp only [Frame.move,Frame.bill]
  have ht := j.tpos
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma change_gram (b s : ℝ) (hs : s^2=1) :
    (quotient k r t*d₀.tau) * remainder ((d₀.move b).atSign s) =
    gramEven k r t (d₀.tau*b^2)-s*(d₀.u*d₀.v*gramOdd k r t (d₀.tau*b^2)) := by
  rw [remainder,mul_sub,mul_left_comm _ (1-_),l.change_speed j j₀ hk,l.strain_eq j]
  unfold gramEven gramOdd
  simp only [←l.center,←l.spread,←l.tilt j₀ hk,Frame.atSign,Frame.move,Frame.sqU,Frame.sqV]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> ring

end Ledger
end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
