module

public import ThreeBody.SpatialWaitResults

/-! # Controlling inverse square weights on two different clocks -/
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
variable {x y w u v N B : ℝ} {i : ℕ → ℕ}
/-- The time of a neighboring minimum can differ from its value on
the tuned orbit by order N² times the change in launch velocity.
Inverse square weights remove this loss. -/
lemma clock_algebra (ht : 20 ≤ t) (hn : 0 < N) (hu : 0 ≤ u) (hu' : u ≤ 6*N)
    (ht' : t ≤ 26*N) (hn' : N ≤ 8*t) (hb : 0 ≤ B)
    (he : |t-u| ≤ 20+B*N^2*(|x|+1/N^2)) :
    |w/N^2-w/t^2*(u/N)^2| ≤
      (32*((20+B)* |w/t^2|+64*B* |w*x|))/N := by
  have ht₀ : 0 < t := by linarith
  have hk : |w/t^2| * N^2* |x| ≤ 64* |w*x| := by
    rw [abs_div,abs_of_pos (show 0 < t^2 by positivity),abs_mul]
    calc
      _ ≤ |w|/t^2*(8*t)^2* |x| := by gcongr
      _ = _ := by field_simp; ring
  have hj : |w/t^2| * |t-u| ≤ (20+B)* |w/t^2|+64*B* |w*x| := by
    calc
      _ ≤ |w/t^2| * (20+B*N^2*(|x|+1/N^2)) := by gcongr
      _ = (20+B)* |w/t^2|+B*(|w/t^2| * N^2* |x|) := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hk hb]
  rw [show w/N^2-w/t^2*(u/N)^2 = (w/t^2*(t-u))*((t+u)/N)/N by field_simp; ring,
    abs_div,abs_of_pos hn,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (t+u)/N by positivity)]
  rw [mul_comm (32:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul hj ((div_le_iff₀ hn).mpr
    (by linarith only [ht',hu'])) (by positivity) (by positivity)) hn.le

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
