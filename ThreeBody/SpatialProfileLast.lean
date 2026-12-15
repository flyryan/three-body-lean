module

public import ThreeBody.SpatialProfileFirst

/-! # Last visit and ratio of the two times, independent of calibration -/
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

theorem last_time (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j)) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun j => √(u j-H.tuned)*sSup (visits b (G j).f)) atTop
      (𝓝 (finish (c*P^2) b)) := by
  have h := finish_limit (c*P^2) hb'
  refine tendsto_order.2 ⟨fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨d,e,hd,hd',he,he',hh,_⟩ := choose_pair hb hb'
      (h.eventually (lt_mem_nhds hz))
    exact (bounds F hf g hp hu G hd hd' he he').mono fun _ hj =>
      lt_of_lt_of_le hh hj.last.1
  obtain ⟨d,e,hd,hd',he,he',_,hh⟩ := choose_pair hb hb'
    (h.eventually (gt_mem_nhds hz))
  exact (bounds F hf g hp hu G hd hd' he he').mono fun _ hj =>
    lt_of_le_of_lt hj.last.2 hh

theorem ratio_times (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j)) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun j => sSup (visits b (G j).f)/sInf (visits b (G j).f)) atTop
      (𝓝 (√((1+b)/(1-b)))) := by
  have hc := g.positive
  have ha : 0 < c*P^2 := by positivity
  have hh : finish (c*P^2) b/start (c*P^2) b = √((1+b)/(1-b)) := by
    have hd := sub_pos.mpr hb'
    unfold finish start
    rw [←Real.sqrt_div (by positivity),show c*P^2/(1-b)/(c*P^2/(1+b))=(1+b)/(1-b)
      by field_simp]
  rw [←hh]
  refine ((last_time F hf g hp hu G hb hb').div (first_time F hf g hp hu G hb hb')
    (by unfold start; positivity)).congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with j hj
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr (sub_pos.mpr hj)).ne'

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
