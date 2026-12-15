module

public import ThreeBody.SpatialNoiseSeparation

/-! # A continuous adjustment pinning every eligible launch to an actual collision -/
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

lemma pin (h₀ : 0 ≤ d) (hd : d ≤ room) (hn : n ≤ 22)
    (hk : k ∈ windows (Curve.constant H.one) d 19629 n) :
    ∃ i, adjust H.one d n k = (Curve.constant H.one).contact i := by
  induction n with
  | zero => simp [windows] at hk
  | succ n ih =>
    rw [adjust,Function.comp_apply]
    rcases (show k ∈ windows (Curve.constant H.one) d 19629 n ∪
        Icc ((Curve.constant H.one).contact (19629+n)-d)
          ((Curve.constant H.one).contact (19629+n)+d) from hk) with hl|hl
    · have ht : k ∈ windows (Curve.constant H.one) (2*d) 19629 n := by
        obtain ⟨i,h₁,h₂,h₃⟩ := (window_iff _ _ _).mp hl
        exact (window_iff _ _ _).mpr ⟨i,h₁,h₂,by linarith only [h₀,h₃]⟩
      rw [unchanged H hd (by omega) ht (adjust_error H h₀ hd (by omega) k)]
      exact ih (by omega) hl
    have hh : k ∉ windows (Curve.constant H.one) (2*d) 19629 n := by
      intro ht
      linarith only [previous H hd (by omega) ht,hl.2,h₀]
    refine ⟨19629+n,?_⟩
    rw [outside H.one hh]
    exact flat_middle (abs_le.mpr ⟨by linarith only [hl.1],by linarith only [hl.2]⟩)

lemma adjust_allowed (h₀ : 0 ≤ d) (hd : d ≤ room) :
    Perturb p d (fun _ => p) (adjust H.one d 22) := by
  intro k _
  exact ⟨H.one,by simpa using adjust_error H h₀ hd (n:=22) le_rfl k⟩

theorem maximal (h₀ : 0 ≤ d) (hd : d ≤ room) :
    collision (fun _ => p) (adjust H.one d 22) = around H.one d := by
  have h := adjust_allowed H h₀ hd
  refine le_antisymm (necessary H h hd) ?_
  intro k hk
  have hm := contained H hd hk
  exact (contact_iff hm H.one (valid hd h hm)).mpr (pin H h₀ hd le_rfl hk)

end Tidal.Shooting.Noise

end ThreeBody.Space
