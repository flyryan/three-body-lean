module

public import ThreeBody.SpatialProfileHigh

/-! # Every short observation starting inside a slightly narrower band finds a visit -/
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

theorem low_inside (g : Laws H c) (hp : 0 < P) (he : 0 < ε) (hb : ε < b) :
    ∀ᶠ k in 𝓝[>] H.tuned, ∀ G : Sweep (φ k) k, ∀ t ≥ 0,
      |(k-H.tuned)*t^2-c*P^2| ≤ ε*((k-H.tuned)*t^2) →
      low G.f t < target b G.f := by
  by_contra h
  rw [not_eventually] at h
  push Not at h
  obtain ⟨u,v,G,x,hu,hx,hv,hh⟩ := bad_sequence H
    (fun k G t => |(k-H.tuned)*t^2-c*P^2| ≤ ε*((k-H.tuned)*t^2) ∧
      target b G.f ≤ low G.f t) h
  have hc := g.positive
  have ht := band_late (a:=c*P^2) (by positivity) he hu hv (fun j => (hh j).1)
  refine separated (a:=c*P^2) (x:=x) (by positivity) he hb ?_ ?_
  · exact le_of_tendsto_of_tendsto (bias_error hx (c*P^2)) (hx.const_mul ε)
      (Eventually.of_forall fun j => (band_iff (hv j)).mpr (hh j).1)
  apply (reverse_sq (quadratic_bounds H g.smooth).1 (bias_positive hu hx) (he.trans hb)).mp
  exact le_of_tendsto_of_tendsto (weighted_target g hu G b hx)
    (scaled_band F hf g hu G ht hx)
    (Eventually.of_forall fun j => mul_le_mul_of_nonneg_left (hh j).2 (sq_nonneg _))

theorem inside (g : Laws H c) (hp : 0 < P) (he : 0 < ε) (hb : ε < b) :
    ∀ᶠ k in 𝓝[>] H.tuned, ∀ G : Sweep (φ k) k, ∀ t ≥ 0,
      |(k-H.tuned)*t^2-c*P^2| ≤ ε*((k-H.tuned)*t^2) →
      ∃ s ∈ Icc t (t+10), lengthAt G.f s < target b G.f := by
  filter_upwards [low_inside F hf g hp he hb] with k hk G t ht hu
  obtain ⟨s,hs,h⟩ := observed_min G ht
  exact ⟨s,hs,h.trans_lt (hk G t ht hu)⟩

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
