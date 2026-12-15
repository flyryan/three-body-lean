module

public import ThreeBody.SpaceFlyoutCoulombPersistent

/-! # When the overall size escapes, stays bounded or returns -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

def spanAt (f : ℝ → Triple3) (t : ℝ) := diameter (f t)

lemma span_nonneg (f : ℝ → Triple3) (t : ℝ) : 0 ≤ spanAt f t :=
  (norm_nonneg _).trans (le_max_left _ _)

lemma inertia_nonneg (M : Masses) (f : ℝ → Triple3) (t : ℝ) : 0 ≤ inertiaAt M f t := by
  rw [Forward.split_size]
  exact add_nonneg (mul_nonneg (inner_pos M).le (sq_nonneg _))
    (mul_nonneg (outer_pos M).le (sq_nonneg _))

def fromSpan (M : Masses) (a : ℝ) := (innerMass M + outerMass M)*a^2
def fromSize (M : Masses) (a : ℝ) := √(a/innerMass M)+√(a/outerMass M)

lemma of_span (M : Masses) (ht : spanAt f t ≤ a) : inertiaAt M f t ≤ fromSpan M a := by
  have h₁ : lengthAt f t ≤ a :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have h₂ := (Ejection.radius_le M (f t)).trans ht
  rw [Forward.split_size,fromSpan,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (inner_pos M).le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (outer_pos M).le)

lemma of_size (ht : inertiaAt M f t ≤ a) : spanAt f t ≤ fromSize M a := by
  rw [Forward.split_size] at ht
  have h₁ : ‖pair (f t)‖ ≤ √(a/innerMass M) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (inner_pos M),mul_comm]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (outer_pos M).le (sq_nonneg _))) ht
  have h₂ : outerRadius M (f t) ≤ √(a/outerMass M) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (outer_pos M),mul_comm]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (inner_pos M).le (sq_nonneg _))) ht
  have hx : innerRadius (f t) ≤ √(a/innerMass M) := h₁
  rw [spanAt,diameter,max_le_iff,max_le_iff,fromSize]
  exact ⟨by linarith only [hx,h₂,(abs_le.mp (Ejection.near_left M (f t))).2],
    h₁.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),
    by linarith only [hx,h₂,(abs_le.mp (Ejection.near_right M (f t))).2]⟩

def Limited (p : ℝ → ℝ) := ∃ a : ℝ, ∀ᶠ t in atTop, p t ≤ a

lemma Limited.excludes (h : Limited p) (k : Tendsto p atTop atTop) : False := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨_,hp,hh⟩ := (ha.and (k.eventually (eventually_gt_atTop a))).exists
  exact hh.not_ge hp

theorem confined_iff (M : Masses) (f : ℝ → Triple3) :
    Limited (inertiaAt M f) ↔ Limited (spanAt f) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨fromSize M a,h.mono fun _ ht => of_size ht⟩
  rintro ⟨a,h⟩
  exact ⟨fromSpan M a,h.mono fun _ ht => of_span M ht⟩

theorem divergent_iff (M : Masses) (f : ℝ → Triple3) :
    Tendsto (inertiaAt M f) atTop atTop ↔ Tendsto (spanAt f) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro a
    filter_upwards [h.eventually (eventually_gt_atTop (fromSpan M a))] with t ht
    exact le_of_not_gt fun hh => ht.not_ge (of_span M hh.le)
  intro h
  apply tendsto_atTop.2
  intro a
  filter_upwards [h.eventually (eventually_gt_atTop (fromSize M a))] with t ht
  exact le_of_not_gt fun hh => ht.not_ge (of_size hh.le)

end Inertia

end Tidal.LongRange

end ThreeBody.Space
