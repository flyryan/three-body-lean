module

public import ThreeBody.SpatialProfileExtract

/-! # Expressing the forecast time band in a bounded coordinate -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
lemma bias_nonneg (hd : 0 ≤ δ) (t : ℝ) : 0 ≤ bias δ t := by
  unfold bias weight
  positivity

lemma compact_error (δ t a : ℝ) (ht : 0 ≤ t) :
    |bias δ t-a*(1-|bias δ t|)| = |δ*t^2-a|/(1+|δ*t^2|) := by
  rcases ht.eq_or_lt with h|h
  · simp [←h,bias,weight]
  rw [rescaled _ _ _ h,abs_div,abs_of_pos (show 0 < 1+|δ*t^2| by positivity)]

lemma compact_bound (δ t b : ℝ) :
    b*bias δ t = b*(δ*t^2)/(1+|δ*t^2|) := by
  rw [bias,weight,abs_mul,abs_of_nonneg (sq_nonneg t)]
  ring

lemma band_iff (ht : 0 ≤ t) :
    |bias δ t-a*(1-|bias δ t|)| ≤ b*bias δ t ↔ |δ*t^2-a| ≤ b*(δ*t^2) := by
  rw [compact_error _ _ _ ht,compact_bound]
  exact div_le_div_iff_of_pos_right (by positivity)

lemma band_reverse (ht : 0 ≤ t) :
    b*bias δ t ≤ |bias δ t-a*(1-|bias δ t|)| ↔ b*(δ*t^2) ≤ |δ*t^2-a| := by
  rw [compact_error _ _ _ ht,compact_bound]
  exact div_le_div_iff_of_pos_right (by positivity)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
