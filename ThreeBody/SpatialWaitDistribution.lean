module

public import ThreeBody.SpatialWaitTransfer

/-! # The same limiting law for pass counts and elapsed physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {P : ℝ}

lemma continuous_distribution : Continuous distribution := by
  let u (x : ℝ) := 2*x/3
  let v (x : ℝ) := 1-1/(3*(max x 1)^2)
  have hu : Continuous u := by unfold u;fun_prop
  have hv : Continuous v := by
    have hn : ∀ x : ℝ, 3*(max x 1)^2 ≠ 0 := by
      intro x
      have hp : 0 < max x 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      positivity
    unfold v
    fun_prop (disch:=exact hn _)
  have hl := hu.if_le hv (f:=fun x : ℝ => x) (g:=fun _ : ℝ => (1:ℝ)) continuous_id
    continuous_const (by intro x hx;change x = 1 at hx;norm_num [u,v,hx])
  apply hl.congr
  intro x
  unfold distribution
  by_cases h : x ≤ 1
  · simp [h,u]
  simp [h,v,max_eq_left (le_of_not_ge h)]

def observed (φ : ℝ → ℝ) (T R : ℝ) :=
  volume.real (before φ T R)/volume.real (close φ R)

/-- Conditional probability with a cutoff in physical time. -/
theorem time_limit (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun i : ℕ => F.date i/((i:ℝ)+1)) atTop (𝓝 P)) (hp : 0 < P)
    (hz : 0 < z) :
    Tendsto (fun h : ℝ => observed φ (z*P/h) (level H c h))
      (𝓝[>] 0) (𝓝 (distribution z)) := by
  have hw := continuous_distribution.tendsto z
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨a,ha,hm,hu⟩ := ((show ∀ᶠ a in 𝓝[<] z, a < z from self_mem_nhdsWithin).and
      (((hw.eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds).and
        (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz)))).exists
    have ht := scaled_share g (show 0 < a from hu)
    filter_upwards [lower_time g F hf hp hu ha,ht.eventually (lt_mem_nhds hm)] with h hh hl
    exact hl.trans_le (div_le_div_of_nonneg_right (measureReal_mono hh
      (finite_before _ _ _)) measureReal_nonneg)
  intro x hx
  obtain ⟨b,hb,hm⟩ := ((show ∀ᶠ b in 𝓝[>] z, z < b from self_mem_nhdsWithin).and
    ((hw.eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)).exists
  have ht := scaled_share g (hz.trans hb)
  filter_upwards [upper_time g F hf hp hz hb,ht.eventually (gt_mem_nhds hm)] with h hh hu
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono hh
    (finite_within H _ _)) measureReal_nonneg) hu

def deadline (H : Curve φ) (c P z R : ℝ) := z*P/stepSize H c R

theorem time (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun i : ℕ => F.date i/((i:ℝ)+1)) atTop (𝓝 P)) (hp : 0 < P)
    (hz : 0 < z) :
    Tendsto (fun R : ℝ => observed φ (deadline H c P z R) R) (𝓝[>] 0)
      (𝓝 (distribution z)) := by
  refine ((time_limit g F hf hp hz).comp (rescale g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  simp only [Function.comp_apply,undo g (show 0 < R from hr),deadline]

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
