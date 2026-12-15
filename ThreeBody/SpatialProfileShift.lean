module

public import ThreeBody.SpatialProfileClock

/-! # From a physical time to the nearby pass on the tuned orbit -/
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
variable (H : Curve φ) (F : Sweep (φ H.tuned) H.tuned)

def budget := 7500*slope (φ H.tuned)

include F in
lemma shifted (G : Sweep (φ k) k) (n : ℕ) (ht : 20 ≤ t) (hd : |t-G.date n| ≤ 20) (w : ℝ) :
    |w/((n:ℝ)+1)^2-w/t^2*(F.date n/((n:ℝ)+1))^2| ≤
      32*((20+budget H)* |w/t^2|+64*budget H* |w*(k-H.tuned)|)/((n:ℝ)+1) := by
  let N := (n:ℝ)+1
  have hn : 1 ≤ N := by unfold N; simp
  have hpos := zero_lt_one.trans_le hn
  have hb : 0 ≤ budget H := by
    have hs : 1 ≤ slope (φ H.tuned) := le_max_left ..
    unfold budget
    linarith
  have hu := G.date_range n
  change G.date n ∈ Icc (N/4) (6*N) at hu
  have ha := abs_le.mp hd
  refine clock_algebra ht hpos (F.date_pos n).le (F.date_range n).2
    (by linarith only [ha.2,hu.2,hn]) (by linarith only [ha.1,hu.1,ht]) hb ?_
  have hh := compare_date H F G n (show 0 < |k-H.tuned|+1/N^2 by positivity)
    (by rw [abs_sub_comm]; exact le_add_of_nonneg_right (by positivity))
  rw [abs_sub_comm] at hh
  exact (abs_sub_le t (G.date n) (F.date n)).trans (add_le_add hd hh)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
