module

public import ThreeBody.SpaceFlyoutLinkMonotone

/-! # The unique vanishing-spin shot at speed or energy fixed in advance -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

theorem graph (g : selects p k) (h : selects q l) :
    480*slope (min p q)* |k-l| ≤ |p-q| := by
  rcases le_total |p-q| (3* |k-l|) with hh|hh
  · have hs := (separates g.speed h.speed g.small.le h.small.le hh).1
    rw [g.target_eq,h.target_eq,sub_zero,abs_zero] at hs
    have he : k = l := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hs]))
    rw [he,sub_self,abs_zero,mul_zero]
    exact abs_nonneg _
  have ht := secant (δ:= |p-q|/3) g.speed h.speed g.small.le h.small.le
    (by linarith only [hh]) (by linarith)
  rw [g.target_eq,h.target_eq,sub_zero,zero_sub,abs_neg,
    le_div_iff₀ (by linarith only [slope_floor (min p q)])] at ht
  linarith only [ht]

theorem speed_control (g : selects p k) (h : selects q l) :
    |k-l| ≤ |p-q|/480 := by
  linarith only [graph g h,mul_le_mul_of_nonneg_right (slope_floor (min p q))
    (abs_nonneg (k-l))]

theorem at_speed (hp : 1 ≤ p) : ∃! k : ℝ, selects p k := by
  obtain ⟨k,D,f,g⟩ := Tilt.fixed_speed hp
  have h : selects p k := ⟨D,f,g⟩
  refine ⟨k,h,fun l h' => sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  simpa only [sub_self,abs_zero,zero_div] using speed_control h' h

lemma energy_unique (g : selects p k) (h : selects q l)
    (he : mass.energyOf initial (Tilt.velocity p k) = mass.energyOf initial (Tilt.velocity q l)) :
    p = q ∧ k = l := by
  have hu := speed_control g h
  have hv := matching_energy g.speed h.speed g.small.le h.small.le he
  constructor <;> apply sub_eq_zero.mp <;> apply abs_nonpos_iff.mp <;> linarith only [hu,hv]

/-- Only the two adjustable velocities vary. The initial positions,
velocity directions, gravity and masses are the ones in Tilt. -/
theorem at_energy (he : -(2/3) ≤ e) :
    ∃! a : ℝ × ℝ, selects a.1 a.2 ∧
      mass.energyOf initial (Tilt.velocity a.1 a.2) = e := by
  obtain ⟨p,k,D,f,g,h⟩ := Tilt.tuned he
  have hs : selects p k := ⟨D,f,g⟩
  refine ⟨(p,k),⟨hs,h⟩,?_⟩
  rintro ⟨q,l⟩ ⟨hw,hq⟩
  obtain ⟨h₁,h₂⟩ := energy_unique hw hs (hq.trans h.symm)
  exact Prod.ext h₁ h₂

end Slow

end Shooting
end Tidal

end ThreeBody.Space
