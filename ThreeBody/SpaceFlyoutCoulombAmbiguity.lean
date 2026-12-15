module

public import ThreeBody.SpaceFlyoutCoulombTag

/-! # Disjointness of the five divergent signatures -/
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


lemma FastMark.not_bound (h : FastMark M p) (k : Listed M N) (g : BoundMark N p) : False := by
  obtain ⟨a,_,b,_,h,hs⟩ := h
  obtain ⟨_,_,_,_,g,hg⟩ := g
  obtain ⟨rfl,rfl⟩ := h.unique g
  rw [hg] at hs
  exact k.marker_lt.not_ge hs

lemma SlowMark.not_drift (h : SlowMark M p) (k : Listed M N) (g : DriftMark N p) : False := by
  obtain ⟨c,hc,h⟩ := h
  have hh := (h.unique g).2
  rw [hh,mul_pow] at hc
  exact (mul_lt_mul_of_pos_left k.marker_lt (by norm_num : (0:ℝ)<(9/2)^2)).not_ge hc

lemma Logarithmic.not_mixed (h : Logarithmic p a b) (k : MixedMark N p) : False := by
  obtain ⟨_,_,k⟩ := k
  exact (signature_pos N).ne (h.small.unique k).2

lemma FastMark.not_mixed (h : FastMark M p) (k : MixedMark N p) : False := by
  obtain ⟨_,_,_,_,h,_⟩ := h
  exact h.not_mixed k

lemma BoundMark.not_mixed (h : BoundMark M p) (k : MixedMark N p) : False := by
  obtain ⟨_,_,_,_,h,_⟩ := h
  exact h.not_mixed k

def PositiveRate (p : ℝ → ℝ) := ∃ a > 0, Quadratic p a

lemma PositiveRate.excludes (h : PositiveRate p) (k : Quadratic p 0) : False := by
  obtain ⟨_,ha,h⟩ := h
  exact ha.ne' (h.unique k)

lemma FastMark.rate (h : FastMark M p) : PositiveRate p := by
  obtain ⟨_,ha,_,_,h,_⟩ := h
  exact ⟨_,ha,h.leading⟩

lemma MixedMark.rate (h : MixedMark M p) : PositiveRate p := by
  obtain ⟨_,ha,h⟩ := h
  exact ⟨_,ha,h.leading⟩

lemma BoundMark.rate (h : BoundMark M p) : PositiveRate p := by
  obtain ⟨_,ha,_,_,h,_⟩ := h
  exact ⟨_,ha,h.leading⟩

lemma SlowMark.rate (h : SlowMark M p) : Quadratic p 0 := by
  obtain ⟨_,_,h⟩ := h
  exact h.leading

lemma DriftMark.rate (h : DriftMark M p) : Quadratic p 0 :=
  Fractional.leading h

variable {m n₀ : Mode}

theorem UnboundedTrace.unique (h : UnboundedTrace M p m) (k : UnboundedTrace M p n₀) :
    m = n₀ := by
  cases h with
  | fast h =>
    cases k with
    | fast => rfl
    | slow g => exact (h.rate.excludes g.rate).elim
    | bound ha g => exact (h.not_bound ha g).elim
    | mixed _ g => exact (h.not_mixed g).elim
    | drift _ g => exact (h.rate.excludes g.rate).elim
  | slow h =>
    cases k with
    | fast g | bound _ g | mixed _ g => exact (g.rate.excludes h.rate).elim
    | slow => rfl
    | drift ha g => exact (h.not_drift ha g).elim
  | bound ha h =>
    cases k with
    | fast g => exact (g.not_bound ha h).elim
    | slow g | drift _ g => exact (h.rate.excludes g.rate).elim
    | mixed _ g => exact (h.not_mixed g).elim
    | bound hk g => exact congrArg _ ((ha.relative hk).marker_label.mp (h.eq g))
  | mixed ha h =>
    cases k with
    | fast g | bound _ g => exact (g.not_mixed h).elim
    | slow g | drift _ g => exact (h.rate.excludes g.rate).elim
    | mixed hk g => exact congrArg _ ((ha.relative hk).signature_label.mp (h.eq g))
  | drift ha h =>
    cases k with
    | fast g | mixed _ g | bound _ g => exact (g.rate.excludes h.rate).elim
    | slow g => exact (g.not_drift ha h).elim
    | drift hk g => exact congrArg _ ((ha.relative hk).marker_label.mp (h.eq g))

end Inertia

end Tidal.LongRange

end ThreeBody.Space
