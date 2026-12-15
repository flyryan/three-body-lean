module

public import ThreeBody.SpatialNoiseAdjust

/-! # Separated supports keep a sequence of adjustments within one error allowance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
variable {x y z : ℝ} {hp : 1 ≤ p}
variable (H : Signal p)
include H

lemma previous (hd : d ≤ room) (hn : n < 22)
    (hk : k ∈ windows (Curve.constant H.one) (2*d) 19629 n) :
    3*d < k-(Curve.constant H.one).contact (19629+n) := by
  obtain ⟨m,hm,hm',hh⟩ := (window_iff _ _ _).mp hk
  have he := ((all_levels H).adjacent (i:=m) ⟨hm,by omega⟩).1
  have ha := (Curve.constant H.one).ordered.antitone (show m+1 ≤ 19629+n by omega)
  unfold room at hd
  linarith only [he,ha,hd,(abs_le.mp hh).1]

lemma unchanged (hd : d ≤ room) (hn : n < 22)
    (hk : k ∈ windows (Curve.constant H.one) (2*d) 19629 n)
    (hl : |l-k| ≤ d) : flatten ((Curve.constant H.one).contact (19629+n)) d l = l := by
  apply flat_far
  refine le_trans ?_ (le_abs_self _)
  linarith only [previous H hd hn hk,(abs_le.mp hl).1]

theorem adjust_error (h₀ : 0 ≤ d) (hd : d ≤ room) (hn : n ≤ 22) (k : ℝ) :
    |adjust H.one d n k-k| ≤ d := by
  induction n with
  | zero => simpa [adjust]
  | succ n ih =>
    rw [adjust,Function.comp_apply]
    by_cases hk : k ∈ windows (Curve.constant H.one) (2*d) 19629 n
    · have hh := ih (by omega)
      rw [unchanged H hd (by omega) hk hh]
      exact hh
    rw [outside H.one hk]
    exact flat_error h₀ _ _

end Tidal.Shooting.Noise

end ThreeBody.Space
