module

public import ThreeBody.SpatialPassagePhases

/-! # Lower and upper speed bounds at opposite ends of the limiting ellipse -/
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
def lowSpeed (M : Masses) (a b : ℝ) := 2*a*b / gm M
def highSpeed (M : Masses) (a b : ℝ) := 2*gm M / b - lowSpeed M a b

lemma vis_viva (hr : 0 < r) (he : -a ≤ v^2/2 - k/r) :
    2*k ≤ (v^2+2*a)*r := by
  have hh : k/r ≤ v^2/2 + a := by linarith only [he]
  linarith only [(div_le_iff₀ hr).mp hh]

lemma slow_bound (M : Masses) (ha : 0 ≤ a) (hr : 0 < r) (hv : 0 ≤ v)
    (he : -a ≤ v^2/2 - gm M/r) (hj : r*v ≤ b) (hm : v^2 ≤ gm M/r) :
    v ≤ lowSpeed M a b := by
  have hh : gm M ≤ 2*a*r := by
    linarith only [vis_viva hr he,(le_div_iff₀ hr).mp hm]
  apply (le_div_iff₀ (gm_pos M)).mpr
  linarith only [mul_le_mul_of_nonneg_right hh hv,mul_le_mul_of_nonneg_left hj ha]

lemma fast_bound (M : Masses) (ha : 0 ≤ a) (hr : 0 < r) (hv : 0 ≤ v)
    (he : -a ≤ v^2/2 - gm M/r) (hj : r*v ≤ b) (hm : gm M/r ≤ v^2) :
    highSpeed M a b ≤ v := by
  have hk := gm_pos M
  have hu : gm M ≤ b*v := by
    linarith only [(div_le_iff₀ hr).mp hm,mul_le_mul_of_nonneg_right hj hv]
  have hp : 0 < v := by
    by_contra! hn
    rw [le_antisymm hn hv,mul_zero] at hu
    exact hk.not_ge hu
  have hb := (mul_pos hr hp).trans_le hj
  have hh : 2*gm M*v ≤ (v^2+2*a)*b := by
    linarith only [mul_le_mul_of_nonneg_right (vis_viva hr he) hp.le,
      mul_le_mul_of_nonneg_left hj (show 0 ≤ v^2+2*a by positivity)]
  rw [highSpeed,sub_le_iff_le_add,div_le_iff₀ hb]
  apply le_of_mul_le_mul_right _ hp
  have he' : 2*a*b ≤ lowSpeed M a b*(b*v) := by
    have hz : 0 ≤ lowSpeed M a b := div_nonneg (by positivity) hk.le
    exact (div_mul_cancel₀ _ hk.ne').ge.trans (mul_le_mul_of_nonneg_left hu hz)
  linarith only [hh,he']

theorem binary_speeds {X Y : ℝ → E} (g : Comparison M f X Y W T) (hu : Envelope M f a b) :
    (∃ t, ‖Y t‖ ≤ lowSpeed M a b) ∧ (∃ t, highSpeed M a b ≤ ‖Y t‖) := by
  obtain ⟨⟨t,ht,hh⟩,s,hs,hl⟩ := apses g
  obtain ⟨he,hj⟩ := readings g hu s
  obtain ⟨he',hj'⟩ := readings g hu t
  rw [hs] at hj
  rw [ht] at hj'
  exact ⟨⟨s,slow_bound M hu.1 (g.law.clear s) (norm_nonneg _) he hj hl⟩,
    ⟨t,fast_bound M hu.1 (g.law.clear t) (norm_nonneg _) he' hj' hh⟩⟩

end Tidal.Passage

end ThreeBody.Space
