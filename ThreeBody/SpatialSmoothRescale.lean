module

public import ThreeBody.SpatialSmoothFactor

/-! # The distance law with both the launch and pass varying -/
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

lemma weighted {ι : Type} {l : Filter ι} {j r h a : ι → ℝ}
    (hh : ∀ᶠ i in l, Peri (h i) (j i) (r i))
    (hj : Tendsto j l (𝓝 0)) (ha : Tendsto (fun i => a i*j i) l (𝓝 b)) :
    Tendsto (fun i => (a i)^2*r i) l (𝓝 (b^2/4)) := by
  have hh₁ := (ha.pow 2).div_const 4
  have hh₂ := hh₁.add (((ha.pow 2).mul (hj.pow 2)).div_const 15)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div,add_zero] at hh₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh₁ hh₂ ?_ ?_
  · filter_upwards [hh] with i hi
    rw [mul_pow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hi.range.1 (sq_nonneg _)
  filter_upwards [hh] with i hi
  linarith only [mul_le_mul_of_nonneg_left hi.correction.2 (sq_nonneg (a i))]

variable (H : Curve φ)
include H

lemma scaled_pass {u a : ℕ → ℝ} (hv : ContDiffAt ℝ 1 φ H.tuned)
    (hu : Tendsto u atTop (𝓝 H.tuned))
    (ha : Tendsto (fun n => a n*(u n-H.contact n)) atTop (𝓝 b)) :
    Tendsto (fun n => a n*passSpin φ n (u n)) atTop
      (𝓝 (b*deriv (finalSpin φ) H.tuned)) := by
  have hs := two_launches H H.aims.small hv hu H.accumulates
  refine (ha.mul hs).congr fun n => ?_
  dsimp
  rw [mul_assoc,mul_comm (u n - H.contact n),factor_apply]
  simp only [passSpin,(H.index n).2,sub_zero]

lemma pass_vanishes {u : ℕ → ℝ} (hv : ContDiffAt ℝ 1 φ H.tuned)
    (hu : Tendsto u atTop (𝓝 H.tuned)) :
    Tendsto (fun n => passSpin φ n (u n)) atTop (𝓝 0) := by
  simpa only [sub_self,one_mul,zero_mul] using scaled_pass H (a:=fun _ => 1) hv hu
    ((hu.sub H.accumulates).const_mul 1)

/-- One formula includes exact contacts, near misses and perturbations
which are much larger than the spacing of consecutive contact velocities. -/
theorem scaled_distance (hv : ContDiffAt ℝ 1 φ H.tuned)
    {u a : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 H.tuned))
    (G : ∀ n, Sweep (φ (u n)) (u n))
    (ha : Tendsto (fun n => a n*(u n-H.contact n)) atTop (𝓝 b)) :
    Tendsto (fun n => (a n)^2*lengthAt (G n).f ((G n).date n)) atTop
      (𝓝 ((b*deriv (finalSpin φ) H.tuned)^2/4)) := by
  refine weighted (h:=fun n => (G n).heat ((G n).tick n)) ?_
    (pass_vanishes H hv hu) (scaled_pass H hv hu ha)
  filter_upwards with n
  rw [passSpin,(G n).measure_eq]
  exact (G n).peri n

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
