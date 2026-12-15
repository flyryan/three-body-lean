module

public import ThreeBody.SpatialSmoothRescale

/-! # A single rescaled parabola for contacts and near misses -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open BoundedPair (lengthAt)
variable (H : Curve φ)
include H

/-- Even if the error vanishes arbitrarily fast, the distance on a
moving pass is asymptotic to a fixed multiple of its square. -/
theorem ratio (hv : ContDiffAt ℝ 1 φ H.tuned)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 H.tuned))
    (G : ∀ n, Sweep (φ (u n)) (u n))
    (hc : ∀ᶠ n in atTop, u n ≠ H.contact n) :
    Tendsto (fun n => lengthAt (G n).f ((G n).date n) / (u n-H.contact n)^2)
      atTop (𝓝 ((deriv (finalSpin φ) H.tuned)^2/4)) := by
  have hh : Tendsto (fun n => (u n-H.contact n)⁻¹*(u n-H.contact n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc] with n h
    exact (inv_mul_cancel₀ (sub_ne_zero.mpr h)).symm
  simpa only [one_mul,inv_pow,inv_mul_eq_div] using scaled_distance H hv hu G hh

/-- At the scale where the starting error competes with the contact
offset, the graph of the rescaled distance converges to a parabola. -/
theorem parabola (hv : ContDiffAt ℝ 1 φ H.tuned)
    {u : ℕ → ℝ} (G : ∀ n, Sweep (φ (u n)) (u n))
    (ha : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(u n-H.tuned)) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^4*lengthAt (G n).f ((G n).date n))
      atTop (𝓝 (((a-b)*deriv (finalSpin φ) H.tuned)^2/4)) := by
  have hg : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hu : Tendsto u atTop (𝓝 H.tuned) := by
    have ht := (ha.div_atTop hg).add_const H.tuned
    rw [zero_add] at ht
    refine ht.congr fun n => ?_
    have hp : ((n:ℝ)+1)^2 ≠ 0 := by positivity
    simp only [mul_div_cancel_left₀ _ hp,sub_add_cancel]
  have hd := ha.sub hb
  simp only [←mul_sub, sub_sub_sub_cancel_right] at hd
  refine (scaled_distance H hv hu G hd).congr fun n => ?_
  simp only [←pow_mul]

/-- One explicit coefficient works for every sequence of perturbed
launches, including one that hits a collision on every selected pass. -/
theorem scaling (hv : ContDiffAt ℝ 1 φ H.tuned) :
    ∃ c > 0, Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop (𝓝 c) ∧
    ∀ {a : ℝ} {u : ℕ → ℝ} (G : ∀ n, Sweep (φ (u n)) (u n)),
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(u n-H.tuned)) atTop (𝓝 a) →
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^4*lengthAt (G n).f ((G n).date n))
        atTop (𝓝 (((a-c)*deriv (finalSpin φ) H.tuned)^2/4)) := by
  obtain ⟨c,hc,hs⟩ := exact_constant H hv
  exact ⟨c,hc,hs,fun G ha => parabola H hv G ha hs⟩

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
