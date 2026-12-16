module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownPrice

/-! # When a pair of stationary trial velocities is possible. -/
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

def bill (d₀ : Frame) := d₀.G*d₀.mixing*d₀.A*d₀.tau

namespace Valid
variable {d₀ : Frame} (j : d₀.Valid)
include j

lemma mix_pos : 0 < d₀.mixing :=
  div_pos (mul_pos (sub_pos.mpr j.body) (sq_pos_of_pos j.plus)) j.bpos

lemma bill_pos : 0 < d₀.bill :=
  mul_pos (mul_pos (mul_pos (one_pos.trans j.total) j.mix_pos) j.plus) j.tpos

lemma full : d₀.singleMass < d₀.whole :=
  lt_mul_of_one_lt_left j.single j.total

lemma mass_identity : 4*(d₀.skew^2+4*d₀.mixing)^3=81*(d₀.whole-d₀.singleMass)^2 := by
  have hm := j.gravity
  unfold sqU sqV at hm
  have hu := j.une
  have hv := j.vne
  have hx : d₀.skew^2+4*d₀.mixing=(4*d₀.K-3*d₀.m^2)*d₀.A^2/d₀.v^2 := by
    unfold skew mixing
    field_simp
    ring
  rw [hx,whole,←sub_one_mul]
  unfold singleMass
  field_simp
  linear_combination 81*d₀.A^6*hm

lemma budget (hi : Lift.Possible (d₀.atSign 1)) : d₀.bill≤d₀.L := by
  have h : 0 ≤ d₀.L/d₀.tau-1*d₀.G*d₀.mixing*d₀.A := (sq_nonneg _).trans hi.speed
  rw [one_mul] at h
  exact (le_div_iff₀ j.tpos).mp (sub_nonneg.mp h)

omit j in
lemma cos_bound (ha : d₀.sqU+d₀.sqV<1/36) (hs : s^2=1) :
    (d₀.u+s*d₀.v)^2≤1 := by
  unfold sqU sqV at ha
  have h := sq_nonneg (d₀.u-s*d₀.v)
  nlinarith only [h,ha,congrArg (fun m : ℝ => m*d₀.v^2) hs]

lemma floor (hl : d₀.bill≤d₀.L) (hs : s≤1) :
    0≤(d₀.atSign s).V := by
  apply sub_nonneg.mpr
  have hp := one_pos.trans j.total
  have hm := j.mix_pos
  have hA := j.plus
  exact (le_div_iff₀ j.tpos).mpr (le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hp.le hs) hm.le) hA.le) j.tpos.le) hl)

theorem possible (hl : d₀.bill≤d₀.L) (ha : d₀.sqU+d₀.sqV<1/36)
    (hp : d₀.p=0) (hq : d₀.q=0) (hs : s^2=1) :
    Lift.Possible (d₀.atSign s) := by
  have hc : (d₀.atSign s).z^2≤1 := cos_bound ha hs
  have hv := j.floor hl (show s≤1 by nlinarith)
  have hz : (d₀.atSign s).p=0 := hp
  have hy : (d₀.atSign s).y=0 := by simp [atSign,hp,hq]
  refine ⟨j.size,j.cusp_pos,j.single,j.full,?_,j.mass_identity,hc,?_,?_⟩
  · simp only [atSign,cusp,whole]
    ring
  · rw [hz,zero_pow (by decide : 2≠0)]
    exact hv
  rw [hz,hy,zero_mul,sub_zero,zero_pow (by decide : 2≠0),sub_zero]
  exact mul_nonneg (sub_nonneg.mpr hc) hv

end Valid
end Frame

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
