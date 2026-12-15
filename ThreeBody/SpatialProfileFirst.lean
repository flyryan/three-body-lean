module

public import ThreeBody.SpatialProfileContinuity

/-! # The first time the pair reaches a prescribed fraction of the late gap -/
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
variable {p d e : ℝ} {f : ℝ → Triple3}
variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

lemma bounds (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hd : 0 < d) (hd' : d < b) (he : b < e) (he' : e < 1) :
    ∀ᶠ j in atTop, Ends (c*P^2) b d e (u j-H.tuned) (G j).f := by
  have hc := g.positive
  filter_upwards [hu.eventually (bands F hf g hp hd hd' he he'),
    hu.eventually self_mem_nhdsWithin] with j hj hk
  exact extrema (G j) (by positivity) hd (hd'.trans (he.trans he'))
    (sub_pos.mpr hk) (hj (G j)).1 (hj (G j)).2

lemma exists_times (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j)) (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ j in atTop, IsLeast (visits b (G j).f) (sInf (visits b (G j).f)) ∧
      IsGreatest (visits b (G j).f) (sSup (visits b (G j).f)) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  obtain ⟨e,he,he'⟩ := exists_between hb'
  exact (bounds F hf g hp hu G hd hd' he he').mono fun _ hj => ⟨hj.earliest,hj.latest⟩

theorem first_time (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j)) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun j => √(u j-H.tuned)*sInf (visits b (G j).f)) atTop
      (𝓝 (start (c*P^2) b)) := by
  have h := start_limit (c*P^2) hb
  refine tendsto_order.2 ⟨fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨d,e,hd,hd',he,he',_,hh⟩ := choose_pair hb hb'
      (h.eventually (lt_mem_nhds hz))
    exact (bounds F hf g hp hu G hd hd' he he').mono fun _ hj =>
      lt_of_lt_of_le hh hj.first.1
  obtain ⟨d,e,hd,hd',he,he',hh,_⟩ := choose_pair hb hb'
    (h.eventually (gt_mem_nhds hz))
  filter_upwards [bounds F hf g hp hu G hd hd' he he',
    (short hu _).eventually (gt_mem_nhds hh)] with j hj hh'
  exact lt_of_le_of_lt hj.first.2 hh'

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
