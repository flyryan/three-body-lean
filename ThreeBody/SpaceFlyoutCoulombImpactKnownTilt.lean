module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownSeed

/-! # A nonvanishing pivot for the seventeenth row -/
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

/-- The seventeenth equation is linear in the two velocities, and
its second coefficient cannot vanish on this branch. -/
def axial (d₀ : Frame) :=
  (750*d₀.sqU+2250*d₀.sqV+2250)*d₀.m +
    (6615*(d₀.sqU+d₀.sqV)+5670)*d₀.K

def lateral (d₀ : Frame) :=
  (4500*(d₀.sqU-d₀.sqV)-900)*d₀.m+13230*(d₀.sqU-d₀.sqV)*d₀.K

def tilt (d₀ : Frame) := -d₀.axial/d₀.lateral

/-- Starting with the normal representative, restore a chosen rate
while keeping the even equation at order sixteen. -/
def move (d₀ : Frame) (b : ℝ) : Frame :=
  {d₀ with p:=b, q:=d₀.tilt*b, L:=d₀.L-d₀.tau*(b^2/2+2*(d₀.tilt*b)^2/5)}

variable {d₀ : Frame}

theorem lateral_pos (j : d₀.Valid) (l : d₀.Levels n) : 0<d₀.lateral := by
  have hb := j.base l.r12 l.r14 l.r16
  have hm := neg_pos.mpr hb.negative
  have hk := (sq_nonneg d₀.m).trans_lt j.body
  have hK := (div_lt_iff₀ hm).mp hb.ratio_bound
  have hu : d₀.sqU<1/36 := by linarith only [hb.small,j.bpos]
  have hv : d₀.sqV<1/36 := by linarith only [hb.small,j.apos]
  unfold lateral
  linarith only [hm,hK,mul_lt_mul_of_pos_right hu hm,mul_lt_mul_of_pos_right hv hk,
    mul_pos j.bpos hm,mul_pos j.apos hk]

lemma line (d₀ : Frame) : d₀.eq17=d₀.axial*d₀.p+d₀.lateral*d₀.q := by
  unfold eq17 axial lateral
  ring

lemma restore (j : d₀.Valid) (l : d₀.Levels n) (hn : 17≤n) :
    d₀.normal.move d₀.p=d₀ := by
  have h := l.r17 hn
  rw [line] at h
  have ht : d₀.tilt*d₀.p=d₀.q := by
    rw [tilt,div_mul_eq_mul_div,div_eq_iff (lateral_pos j l).ne']
    linarith only [h]
  have he : d₀.normal.tilt=d₀.tilt := rfl
  rw [move,he,ht]
  simp only [normal,tau,increment,add_sub_cancel_right]

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
