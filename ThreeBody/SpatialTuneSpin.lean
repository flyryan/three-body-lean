module

public import ThreeBody.SpatialTuneChoice
public import ThreeBody.SpaceFlyoutRadialDepth

/-! # Uniform angular momentum bounds for every trial -/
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

namespace Trial
variable (H : Trial p k D f)
include H

lemma tide (ht : 0 ≤ t) : |target p k - signed f t| ≤ 1/50000 := by
  apply (H.uncertainty ht).trans
  rw [div_le_div_iff₀ (mul_pos H.tail.pace (sq_pos_of_pos (H.tail.positive ht))) (by norm_num)]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) (H.clear ht) 2
  linarith only [mul_le_mul (Tilt.pace_min H.fast) hb (by norm_num) H.tail.pace.le]

lemma small_target : |target p k| ≤ 11/1000 := by
  linarith only [H.small,H.initial_error,abs_sub_abs_le_abs_sub (target p k) k]

lemma small_spin (ht : 0 ≤ t) : |signed f t| ≤ 11/1000 := by
  have hv := H.tide ht
  rw [abs_sub_comm] at hv
  linarith only [H.small,H.initial_error,abs_sub_abs_le_abs_sub (target p k) k,
    abs_sub_abs_le_abs_sub (signed f t) (target p k),hv]

lemma areas (ht : 0 ≤ t) :
    (signed f t)^2 + (pairing f t)^2 =
    4*lengthAt f t + 2*instant mass H.leg.e f t*(lengthAt f t)^2 := by
  have hh := H.leg.areas ht
  rw [H.norm_spin ht,sq_abs,two] at hh
  linarith only [hh]

end Trial

/-- One launch with its physical time indexed by regular pair time. -/
structure Sweep (p k : ℝ) where
  D : Set ℝ
  f : ℝ → Triple3
  α : ℝ → ℝ
  trial : Trial p k D f
  ray : Ray trial.leg α

lemma sweep (hp : 1 ≤ p) (hk : |k| ≤ 1/100) : Nonempty (Sweep p k) := by
  obtain ⟨D,g⟩ := actual hp hk
  obtain ⟨α,H⟩ := g.exists_ray
  exact ⟨D,_,α,g,H⟩

end Tidal.Shooting.Slow

end ThreeBody.Space
