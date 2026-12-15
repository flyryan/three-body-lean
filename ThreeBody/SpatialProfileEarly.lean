module

public import ThreeBody.SpatialProfileWindow

/-! # Tiny gaps cannot occur in a bounded time near the tuned launch -/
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
lemma tiny_late (H : Curve φ) (hu : Tendsto u atTop (𝓝 H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (hv : ∀ᶠ j in atTop, 0 ≤ v j)
    (hr : Tendsto (fun j => lengthAt (G j).f (v j)) atTop (𝓝 0)) :
    Tendsto v atTop atTop := by
  refine tendsto_atTop.2 fun T => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(T+10))
  let d := (H.contact n-H.tuned)/2
  have hd : 0 < d := div_pos (sub_pos.mpr (H.above n)) (by norm_num)
  let R := min 1 (246/1000*d^2)
  have hp : 0 < R := lt_min one_pos (by positivity)
  filter_upwards [hv,hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd)),
    hr.eventually (gt_mem_nhds hp)] with j ht hj hr'
  obtain ⟨m,hm,he⟩ := witness (G j) (show R ≤ 1 from min_le_left ..) ht hr'
  rcases le_total n m with h|h
  · have hh : (n:ℝ) ≤ m := by exact_mod_cast h
    linarith only [hn,hh,hm,((G j).date_range m).1]
  have hl : d ≤ H.contact m-u j := by
    have he' : 2*d=H.contact n-H.tuned := by unfold d; ring
    linarith only [hj,he',H.ordered.antitone h]
  have hw := pow_le_pow_left₀ hd.le hl 2
  rw [sub_sq_comm] at hw
  have hg := (H.pass (G j) m).1
  exact (he.not_ge ((min_le_right ..).trans ((mul_le_mul_of_nonneg_left hw
    (by norm_num : (0:ℝ) ≤ 246/1000)).trans hg))).elim

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
