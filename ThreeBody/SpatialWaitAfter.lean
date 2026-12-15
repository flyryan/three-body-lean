module

public import ThreeBody.SpatialWaitEarly

/-! # Every remaining launch near the limit succeeds after the transition -/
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
variable {N : ℕ}

lemma after_in (g : Laws H c) (hh : 0 < h) (hm : level H c h ≤ 1) (N : ℕ) :
    late φ N (level H c h) ⊆ Tube.tail H (3*c*h^3) N := by
  rintro k ⟨hk,hn⟩
  obtain ⟨i,hi⟩ := some_hit H hm hk
  have he : N ≤ i := le_of_not_gt fun hx => hn (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hx,hi⟩⟩)
  have hm := abs_le.mp (outer g hh hi)
  have hl := H.above i
  have hu := H.ordered.antitone he
  constructor <;> linarith

lemma not_before (g : Laws H c) (hh : 0 < h) (hk : k ≤ H.contact N-3*c*h^3) :
    k ∉ within φ N (level H c h) := by
  intro hw
  simp only [within,mem_iUnion] at hw
  obtain ⟨i,hi,hm⟩ := hw
  have he := abs_le.mp (outer g hh hm)
  linarith only [hk,he.1,H.ordered hi]

lemma after_full (g : Laws H c) (hz : 1 < z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Icc H.tuned (H.contact (Tube.cut z h)) ⊆ close φ (level H c h) := by
  have hz' := zero_lt_one.trans hz
  obtain ⟨a,ha,ha'⟩ := exists_between (show 1/z < 1 by rw [div_lt_iff₀ hz'];simpa)
  have hp : 0 < a := lt_trans (by positivity) ha
  have he : 1 < a*z := (div_lt_iff₀ hz').mp ha
  obtain ⟨ε,hε,hl,_,_⟩ := Tube.allowance g hp ha' one_lt_two
  have hq := (Variation.all_time H g.smooth hε).and
    ((continuous_abs.tendsto H.tuned).eventually (gt_mem_nhds H.aims.small))
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp hq
  have ht := (H.accumulates.comp (cut_top hz')).eventually
    (gt_mem_nhds (show H.tuned < H.tuned+δ by linarith))
  have hK := (Tube.dilation hp).eventually (eventual_right g he)
  filter_upwards [ht,hK,self_mem_nhdsWithin] with h hh hi h₁
  rw [dilate_cut hp] at hi
  have hc := g.positive
  have hh' : 0 < h := h₁
  intro k hk
  rw [mem_Icc] at hk
  change H.contact (Tube.cut z h) < H.tuned+δ at hh
  have hx : dist k H.tuned < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hk.1)]
    linarith
  obtain ⟨hu,hv⟩ := hs hx
  refine near_in g hh' hε hl hv.le (fun G => (hu G).2) (Tube.covered H hi ?_)
  exact ⟨(sub_le_self _ (by positivity)).trans hk.1,hk.2.trans (le_add_of_nonneg_right (by positivity))⟩

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
