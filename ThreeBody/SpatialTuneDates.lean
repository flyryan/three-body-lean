module

public import ThreeBody.SpatialTuneIndex

/-! # Uniform physical times and coverage of the future -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma tick_range (n : ℕ) :
    H.tick n ∈ Icc ((n:ℝ)+1) (5*((n:ℝ)+1)) := by
  have h := H.travel le_rfl (H.tick_nonneg n)
  rw [H.angle_zero,H.mark,sub_zero,sub_zero,phaseMark] at h
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  constructor
  · linarith only [h.2,pi_gt_three,mul_le_mul_of_nonneg_left pi_gt_three.le hn,hn]
  linarith only [h.1,pi_lt_four,mul_le_mul_of_nonneg_left pi_lt_four.le hn]

lemma date_range (n : ℕ) :
    H.date n ∈ Icc (((n:ℝ)+1)/4) (6*((n:ℝ)+1)) := by
  have hx := H.tick_nonneg n
  have hv := increase (p₀:=fun u => 11/10*u-H.α u) hx (by
    intro u hu
    exact ⟨_,((hasDerivAt_id' u).const_mul _).sub (H.ray.rate u hu.1),
      by linarith only [H.trial.short (H.ray.nonneg hu.1)]⟩)
  rw [H.ray.start] at hv
  unfold date
  constructor
  · linarith only [H.trial.forward H.ray hx,(H.tick_range n).1]
  linarith only [hv,(H.tick_range n).2,Nat.cast_nonneg (α:=ℝ) n]

lemma date_pos (n : ℕ) : 0 < H.date n := lt_of_lt_of_le (by positivity) (H.date_range n).1

lemma increasing_time : Tendsto H.date atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by norm_num : (0:ℝ) < 1/4))
  intro n
  linarith only [(H.date_range n).1]

lemma through (ht : 0 ≤ t) : ∃ s ≥ 0, H.α s = t :=
  intermediate_value_Ici (fun _ h => (H.ray.rate _ h).continuousAt.continuousWithinAt)
    H.ray.future (H.ray.start.le.trans ht)

lemma release_lt (ht : 0 < t) (hs : 0 ≤ s) (he : H.α s = t) : 0 < s := by
  apply hs.lt_of_ne
  rintro rfl
  rw [H.ray.start] at he
  exact ht.ne he

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
