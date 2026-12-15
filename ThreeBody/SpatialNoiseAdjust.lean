module

public import ThreeBody.SpatialNoiseFlatten

/-! # A single change of velocity on all twenty-two neighborhoods -/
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
lemma flat_between {d : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) :
    flatten z d x ∈ Icc a b := by
  rw [mem_Icc] at hx hz ⊢
  rcases le_total x z with h|h
  · rw [flatten,max_eq_left (min_le_of_left_le h),add_sub_cancel_right]
    exact ⟨le_min hz.1 (le_max_of_le_left hx.1),(min_le_left ..).trans hz.2⟩
  rw [flatten,min_eq_left (le_max_of_le_left h),add_sub_cancel_left]
  exact ⟨le_max_of_le_left hz.1,max_le hz.2 (min_le_of_left_le hx.2)⟩

def adjust (hp : 1 ≤ p) (d : ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | m+1 => flatten ((Curve.constant hp).contact (19629+m)) d ∘ adjust hp d m

lemma adjust_continuous (hp : 1 ≤ p) (d : ℝ) (n : ℕ) : Continuous (adjust hp d n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (flat_continuous ..).comp ih

lemma adjust_monotone (hp : 1 ≤ p) (d : ℝ) (n : ℕ) : Monotone (adjust hp d n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact (flat_monotone ..).comp ih

lemma adjust_mem (H : Signal p) (hn : n ≤ 22) (hk : k ∈ zone) :
    adjust H.one d n k ∈ zone := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    exact flat_between (ih (by omega)) ((H.indices (19629+n)).mpr
      (by rw [mem_Icc];constructor <;> omega))

lemma outside (hp : 1 ≤ p) (hn : k ∉ windows (Curve.constant hp) (2*d) 19629 n) :
    adjust hp d n k = k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [windows,mem_union,not_or] at hn
    rw [adjust,Function.comp_apply,ih hn.1]
    apply flat_far
    apply le_of_not_ge
    intro h
    have hh := abs_le.mp h
    exact hn.2 ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

end Tidal.Shooting.Noise

end ThreeBody.Space
