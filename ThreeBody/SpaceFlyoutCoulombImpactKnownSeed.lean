module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownCramer

/-! # The normal representative over one candidate root -/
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

/-- At positive m₂−m₃ the half difference has to be negative.
The mean and half difference have the same sign. -/
def oriented (M : Masses) (x : ℝ) := if contrast M<0 then √x else -√x

def seed (M : Masses) (ℓ t : ℝ) : Frame :=
  let k := curvature M
  let r := offset M
  let a := meanSq k r t
  let b := diffSq k r t
  let K := k*t^2
  let u := oriented M a
  let v := oriented M b
  ⟨outerMass M*ℓ^2, -(contrast M*v)/t, u, v, -t, K, weight M,
    Frame.speed a b (-t) K/(7082460*b), 0, 0⟩

end Locator

namespace Standard
open Locator
variable {d₀ : Frame} (j : Standard M ℓ d₀) (l : d₀.Levels n)
include j l

lemma orient : oriented M d₀.sqU=d₀.u ∧ oriented M d₀.sqV=d₀.v := by
  have h : contrast M*d₀.v<0 := by
    rw [←(div_eq_iff j.valid.vne).mp j.shift]
    exact mul_neg_of_neg_of_pos (j.core l).negative j.valid.plus
  unfold oriented Frame.sqU Frame.sqV
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  have hv := j.valid.mix
  split_ifs with hh
  · have hp : 0<d₀.v := by
      by_contra! hn
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hh.le hn)
    have hu := pos_of_mul_pos_left hv hp.le
    rw [abs_of_pos hp,abs_of_pos hu]
    exact ⟨rfl,rfl⟩
  have hp : d₀.v<0 := by
    by_contra! hn
    exact h.not_ge (mul_nonneg (le_of_not_gt hh) hn)
  have hu : d₀.u<0 := by
    by_contra! hn
    exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos hn hp.le)
  simp [abs_of_neg hu,abs_of_neg hp]

theorem origin : seed M ℓ (-d₀.m)=d₀.normal := by
  have hx : -(contrast M*d₀.v)/(-d₀.m)=d₀.A := by
    rw [div_eq_iff (j.location l).1.ne',←(div_eq_iff j.valid.vne).mp j.shift]
    ring
  have hl : Frame.speed d₀.sqU d₀.sqV d₀.m d₀.K/(7082460*d₀.sqV)=
      d₀.L+d₀.tau*d₀.increment := by
    rw [Frame.energy_eq l.r12,l.r16,div_eq_iff (mul_pos (by norm_num) j.valid.bpos).ne']
    unfold Frame.increment
    ring
  simp only [seed,←(j.angles l).1,←(j.angles l).2,←j.mix_ratio l,
    (j.orient l).1,(j.orient l).2,hx,neg_neg,←j.size,←j.whole,hl]
  rfl

end Standard

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
