module

public import ThreeBody.SpatialTuneCycle

/-! # The radial phase advances at a uniformly positive rate -/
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

def drive (s : ℝ) := 4+2*H.heat s+H.flux s
def speed (s : ℝ) := 2-H.line s*(H.drive s*H.radius s)/H.power s

lemma spin_band (hs : 0 ≤ s) : |H.spin s| ≤ 11/1000 :=
  H.trial.small_spin (H.ray.nonneg hs)

lemma line_band (hs : 0 ≤ s) : |H.line s| ≤ 6/5 := by
  rw [abs_le,line]
  constructor <;> linarith only [(H.size hs).1,(H.size hs).2]

lemma drive_band (hs : 0 ≤ s) : |H.drive s| ≤ 21/100 := by
  rw [abs_le,drive]
  have hv := abs_le.mp (H.influence hs)
  constructor <;> linarith only [hv.1,hv.2,(H.energy hs).1,(H.energy hs).2]

lemma amplitude (hs : 0 ≤ s) :
    3/4 ≤ H.power s ∧ H.power s ≤ 5/4 := by
  rw [H.norm_id hs]
  have hk := pow_le_pow_left₀ (abs_nonneg _) (H.spin_band hs) 2
  rw [sq_abs] at hk
  have hh := pow_le_pow_left₀ (H.size hs).1 (H.size hs).2 2
  constructor
  · linarith only [hk,hh,mul_le_mul_of_nonneg_right (H.energy hs).1 (sq_nonneg (H.radius s))]
  linarith only [sq_nonneg (H.spin s),hh,
    mul_le_mul_of_nonneg_right (H.energy hs).2 (sq_nonneg (H.radius s))]

lemma positive (hs : 0 ≤ s) : 0 < H.power s := lt_of_lt_of_le (by norm_num) (H.amplitude hs).1

lemma speed_band (hs : 0 ≤ s) :
    H.speed s ∈ Icc (8/5) (12/5) := by
  have m : |H.line s*(H.drive s*H.radius s)/H.power s| ≤ 2/5 := by
    rw [abs_div,abs_of_pos (H.positive hs),div_le_iff₀ (H.positive hs),abs_mul,abs_mul,
      abs_of_nonneg (H.size hs).1]
    apply le_trans (mul_le_mul (H.line_band hs)
      (mul_le_mul (H.drive_band hs) (H.size hs).2 (H.size hs).1 (by norm_num))
      (mul_nonneg (abs_nonneg _) (H.size hs).1) (by norm_num))
    linarith only [(H.amplitude hs).1]
  rw [speed]
  constructor <;> linarith only [(abs_le.mp m).1,(abs_le.mp m).2]

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
