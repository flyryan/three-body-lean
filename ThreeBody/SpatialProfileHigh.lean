module

public import ThreeBody.SpatialProfileSubsequence
public import ThreeBody.SpatialProfileEarly

/-! # Outside a slightly wider band there are no visits at any physical time -/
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
variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

lemma scaled_band (g : Laws H c) (hu : Tendsto u atTop (𝓝[>] H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (hv : Tendsto v atTop atTop)
    (hx : Tendsto (fun j => bias (u j-H.tuned) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => (weight (u j-H.tuned) (v j))^2*low (G j).f (v j)) atTop
      (𝓝 (quadratic H*(x-c*P^2*(1-|x|))^2)) := by
  refine window F hf g (hu.mono_right nhdsWithin_le_nhds) G hv hx ?_
  refine (hx.abs.const_sub 1).congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with j hj
  exact (time_part _ hj).symm

theorem no_outside (g : Laws H c) (hp : 0 < P) (hb : 0 < b) (he : b < ε) :
    ∀ᶠ k in 𝓝[>] H.tuned, ∀ G : Sweep (φ k) k, ∀ t ≥ 0,
      lengthAt G.f t ≤ target b G.f →
      |(k-H.tuned)*t^2-c*P^2| < ε*((k-H.tuned)*t^2) := by
  by_contra h
  rw [not_eventually] at h
  push Not at h
  obtain ⟨u,v,G,x,hu,hx,hv,hh⟩ := bad_sequence H
    (fun k G t => lengthAt G.f t ≤ target b G.f ∧
      ε*((k-H.tuned)*t^2) ≤ |(k-H.tuned)*t^2-c*P^2|) h
  have ht := tiny_late H (hu.mono_right nhdsWithin_le_nhds) G (Eventually.of_forall hv)
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hh j).1) (target_limit g hu G b))
  have hc := g.positive
  refine separated (a:=c*P^2) (x:=x) (by positivity) hb he ?_ ?_
  · apply (compare_sq (quadratic_bounds H g.smooth).1 (bias_positive hu hx) hb).mp
    refine le_of_tendsto_of_tendsto (scaled_band F hf g hu G ht hx)
      (weighted_target g hu G b hx) ?_
    filter_upwards with j
    exact mul_le_mul_of_nonneg_left ((observed_le (G j).f
      (show v j ∈ Icc (v j) (v j+10) from ⟨le_rfl,by linarith⟩)).trans
        (hh j).1) (sq_nonneg _)
  exact le_of_tendsto_of_tendsto (hx.const_mul ε) (bias_error hx (c*P^2))
    (Eventually.of_forall fun j => (band_reverse (hv j)).mpr (hh j).2)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
