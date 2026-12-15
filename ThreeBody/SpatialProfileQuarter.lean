module

public import ThreeBody.SpatialProfileLast
public import ThreeBody.SpatialProfileClosest

/-! # The quarter-gap example and a calibration-free ratio -/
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

/-- At one quarter of the eventual pericenter distance, the last time
is asymptotically √3 times the first one. -/
theorem quarter (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j)) :
    let S := fun j => {t : ℝ | 0 ≤ t ∧ lengthAt (G j).f t ≤
      liminf (lengthAt (G j).f) atTop/4}
    (∀ᶠ j in atTop, IsLeast (S j) (sInf (S j)) ∧ IsGreatest (S j) (sSup (S j))) ∧
    Tendsto (fun j => sSup (S j)/sInf (S j)) atTop (𝓝 (√3)) := by
  intro S
  have hs : S = fun j => visits (1/2) (G j).f := by
    funext j
    unfold S visits target
    rw [show (1/2:ℝ)^2*liminf (lengthAt (G j).f) atTop =
      liminf (lengthAt (G j).f) atTop/4 by ring]
  rw [hs]
  refine ⟨exists_times F hf g hp hu G (by norm_num) (by norm_num),?_⟩
  have hh := ratio_times F hf g hp hu G (by norm_num : (0:ℝ)<1/2) (by norm_num)
  rwa [show ((1:ℝ)+1/2)/(1-1/2)=3 by norm_num] at hh

theorem relative_nearest (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hm : ∀ᶠ j in atTop, Steps.Hit (G j).f (v j))
    (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun j => sInf (visits b (G j).f)/v j) atTop (𝓝 (1/√(1+b))) ∧
    Tendsto (fun j => sSup (visits b (G j).f)/v j) atTop (𝓝 (1/√(1-b))) := by
  have hc := g.positive
  have hh := scaled_nearest F hf g hp hu G hm
  have ha : 0 < P*√c := by positivity
  have he : ∀ y : ℝ, √(c*P^2/y)/(P*√c) = 1/√y := by
    intro y
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul hc.le,Real.sqrt_sq hp.le,
      mul_comm (√c),div_right_comm,div_self ha.ne']
  rw [←he,←he]
  constructor
  · refine ((first_time F hf g hp hu G hb hb').div hh ha.ne').congr' ?_
    filter_upwards [hu.eventually self_mem_nhdsWithin] with j hj
    exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr (sub_pos.mpr hj)).ne'
  refine ((last_time F hf g hp hu G hb hb').div hh ha.ne').congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with j hj
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr (sub_pos.mpr hj)).ne'

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
