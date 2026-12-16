module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownTilt

/-! # Restoring a nonnegative speed from one affine equation -/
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

namespace Frame

set_option maxRecDepth 8000
set_option maxHeartbeats 4800000 in
lemma affine (d₀ : Frame) (x : ℝ) :
    (d₀.move x).eq18=(d₀.move 0).eq18+
      x^2*((d₀.move 1).eq18-(d₀.move 0).eq18) := by
  simp only [eq18,move,sqU,sqV,tau]
  ring

lemma no_shift (d₀ : Frame) (hp : d₀.p=0) (hq : d₀.q=0) : d₀.move 0=d₀ := by
  rw [move,mul_zero,←hp]
  rw [show d₀.p^2/2+2*d₀.p^2/5=0 by rw [hp]; norm_num,mul_zero,sub_zero]
  congr 1
  exact hp.trans hq.symm

/-- The only possible nonnegative speed if the normal representative
does not solve the eighteenth equation. -/
def restoring (d₀ : Frame) : ℝ :=
  √(d₀.eq18/(d₀.eq18-(d₀.move 1).eq18))

lemma retrace {d₀ : Frame} (j : d₀.Valid) (l : d₀.Levels 18)
    (hp : 0≤d₀.p) (hne : d₀.normal.eq18≠0) :
    d₀.normal.move d₀.normal.restoring=d₀ := by
  have he := affine d₀.normal d₀.p
  rw [restore j l (by decide),no_shift _ rfl rfl,l.r18 le_rfl] at he
  have ht : d₀.normal.eq18-(d₀.normal.move 1).eq18≠0 := by
    intro hk
    rw [sub_eq_zero.mp hk,sub_self,mul_zero,add_zero] at he
    exact hne (he.trans (sub_eq_zero.mp hk).symm).symm
  have hs : d₀.normal.restoring=d₀.p := by
    unfold restoring
    rw [show d₀.normal.eq18/(d₀.normal.eq18-(d₀.normal.move 1).eq18)=d₀.p^2 from
      (div_eq_iff ht).mpr (by linarith only [he]),Real.sqrt_sq hp]
  rw [hs,restore j l (by decide)]

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
