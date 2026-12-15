module

public import ThreeBody.SpatialTubeComparison

/-! # Uniform length bounds for velocities producing an actual close approach -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable {H : Curve φ} {A B E : Set ℝ}

lemma absorb (ha : volume A ≠ ⊤) (he : volume E ≠ ⊤) (h : B ⊆ A ∪ E) :
    volume.real B ≤ volume.real A + volume.real E :=
  (measureReal_mono h (measure_union_ne_top ha he)).trans (measureReal_union_le ..)

/-- A finite number of isolated collision velocities contributes an error
bounded by a constant times h³, negligible on the h² scale. -/
theorem sandwich (g : Laws H c) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) :
    ∃ N : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      let V := volume.real (close φ (level H c h))
      volume.real (tube H (c*(a*h)^3)) - 2*(3*c*h^3)*N ≤ V ∧
      V ≤ volume.real (tube H (c*(b*h)^3)) + 2*(3*c*h^3)*N := by
  obtain ⟨ε,he,hl,hu,hq⟩ := allowance g ha ha' hb
  have hc := g.positive
  have hv := (Variation.all_time H g.smooth he).and
    ((continuous_abs.tendsto H.tuned).eventually (gt_mem_nhds H.aims.small))
  obtain ⟨N,hN⟩ := thin H c hv
  refine ⟨N,?_⟩
  filter_upwards [hN,self_mem_nhdsWithin] with h ht hp
  have hh : 0 < h := hp
  have hh' : c*(a*h)^3 ≤ 3*c*h^3 := by
    have h₁ : a*h ≤ h := mul_le_of_le_one_left hh.le ha'.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hc.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hf := finite H (inside H (3*c*h^3) N)
  have hm := head_bound H N (show 0 ≤ 3*c*h^3 by positivity)
  constructor
  · rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add_right hm _)
    apply absorb (close_finite φ _) hf
    intro k hk
    by_cases hn : k ∈ head H (3*c*h^3) N
    · exact Or.inr hn
    obtain ⟨hr,hk'⟩ := ht k (le_trans (show H.margin k ≤ _ from hk) hh') hn
    exact Or.inl (near_in g hh he hl hk'.le (fun G => (hr G).2) hk)
  refine le_trans ?_ (add_le_add_right hm _)
  apply absorb (finite H Subset.rfl) hf
  intro k hk
  by_cases hn : k ∈ head H (3*c*h^3) N
  · exact Or.inr hn
  obtain ⟨hr,_⟩ := ht k (broad g hh hk) hn
  exact Or.inl (near_out g hb hh hq hu (fun G => (hr G).1) hk)

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
