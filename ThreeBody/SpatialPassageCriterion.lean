module

public import ThreeBody.SpatialPassageCircle

/-! # An exact criterion for convergence of both individual speeds -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Scattering (Binary Quantified)
variable {X Y : ℝ → E}

lemma difference (M : Masses) (a b : ℝ)
    (h : a + right M*b = 0) (k : a + -left M*b = 0) : b = 0 ∧ a = 0 := by
  have hz : b = 0 := by
    linear_combination h - k - b * Flyout.split M
  exact ⟨hz,by simpa only [hz,mul_zero,add_zero] using h⟩

variable (g : Comparison M f X Y W T)
include g

/-- Both mutual speeds converge precisely when the periodic orbit is
circular and its plane is perpendicular to the escape direction. -/
theorem two_limits :
    (speedLimit f .AB ∧ speedLimit f .AC) ↔ Circle X W := by
  rw [speed_test g (right M) .AB (Flyout.first M),
    speed_test g (-left M) .AC (Flyout.second M),
    fixed_iff g (Flyout.right_pos M).ne',
    fixed_iff g (neg_ne_zero.mpr (Flyout.left_pos M).ne'),circle_iff g]
  constructor
  · rintro ⟨hb,hc⟩
    exact ⟨fun t => (difference M _ _ (hb t) (hc t)).1,
      fun t => (difference M _ _ (hb t) (hc t)).2⟩
  rintro ⟨hx,hw⟩
  constructor <;> intro t <;> rw [hw t,hx t,mul_zero,add_zero]

lemma normal_speed (h : Circle X W) (t : ℝ) : ⟪W,Y t⟫ = 0 := by
  have hh := (hasDerivAt_const t W).inner ℝ (g.law.velocity t)
  simp only [h.2,inner_zero_left,add_zero] at hh
  exact hh.unique (hasDerivAt_const t (0:ℝ))

lemma orthogonal (h : Circle X W) (t : ℝ) : ⟪X t,Y t⟫ = 0 := by
  rw [real_inner_comm]
  exact ((circle_iff g).mp h).1 t

lemma balance (h : Circle X W) (t : ℝ) : ‖Y t‖^2 = gm M / ‖X t‖ := by
  have hh := (g.law.velocity t).inner ℝ (g.law.force t)
  simp only [orthogonal g h] at hh
  have he := hh.unique (hasDerivAt_const t (0:ℝ))
  rw [pull,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have hp := g.law.clear t
  field_simp at he ⊢
  linarith only [he]

end Tidal.Passage

end ThreeBody.Space
