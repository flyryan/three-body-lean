module

public import ThreeBody.SpatialWaitBounds

/-! # What can be found by stopping at a finite pass number? -/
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
/-- Simultaneous for every stopping index N, with a single exceptional
finite prefix of contact settings. -/
theorem sandwich_head (g : Laws H c) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) :
    ∃ K : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ N : ℕ,
      let V := volume.real (within φ N (level H c h))
      volume.real (Tube.head H (c*(a*h)^3) N) - 2*(3*c*h^3)*K ≤ V ∧
      V ≤ 2*(c*(b*h)^3)*N + 2*(3*c*h^3)*K := by
  obtain ⟨ε,he,hl,hu,hq⟩ := Tube.allowance g ha ha' hb
  have hc := g.positive
  have hb' := zero_lt_one.trans hb
  obtain ⟨M,hM⟩ := Variation.uniform_tail H g.smooth he
  have hv := hM.and ((continuous_abs.tendsto H.tuned).eventually (gt_mem_nhds H.aims.small))
  obtain ⟨L,hL⟩ := Tube.thin H c hv
  let K := max L M
  refine ⟨K,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin] with h ht hp
  have hh : 0 < h := hp
  have ht' : c*(a*h)^3 ≤ 3*c*h^3 := by
    have h₁ : a*h ≤ h := mul_le_of_le_one_left hh.le ha'.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hc.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hf := Tube.finite H (Tube.inside H (3*c*h^3) K)
  have hm := Tube.head_bound H K (show 0 ≤ 3*c*h^3 by positivity)
  have hloc : ∀ (k : ℝ) (i : ℕ), |k-H.contact i| ≤ 3*c*h^3 →
      k ∉ Tube.head H (3*c*h^3) K → M ≤ i ∧ |k| ≤ 1/100 ∧
      ∀ G : Sweep (φ k) k, (quadratic H-ε)*(k-H.contact i)^2 ≤ lengthAt G.f (G.date i) ∧
        lengthAt G.f (G.date i) ≤ (quadratic H+ε)*(k-H.contact i)^2 := by
    intro k i hi hk
    have h₀ : M ≤ i := le_of_not_gt fun h =>
      hk ((Tube.head_iff H).mpr ⟨i,lt_of_lt_of_le h (le_max_right ..),hi⟩)
    have h₁ : k ∉ Tube.head H (3*c*h^3) L := by
      intro hx
      obtain ⟨j,hj,hu⟩ := (Tube.head_iff H).mp hx
      exact hk ((Tube.head_iff H).mpr ⟨j,lt_of_lt_of_le hj (le_max_left ..),hu⟩)
    obtain ⟨h₂,h₃⟩ := ht k ((H.margin_pass k i).trans hi) h₁
    exact ⟨h₀,h₃.le,h₂ i h₀⟩
  intro N
  constructor
  · rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add_right hm _)
    apply Tube.absorb (finite_within H _ _) hf
    intro k hk
    by_cases hn : k ∈ Tube.head H (3*c*h^3) K
    · exact Or.inr hn
    obtain ⟨i,hi,hw⟩ := (Tube.head_iff H).mp hk
    obtain ⟨_,hd,hg⟩ := hloc k i (hw.trans ht') hn
    exact Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨hi,inside_pass g hh he hl hd (fun G => (hg G).2) hw⟩⟩)
  refine le_trans ?_ (add_le_add (Tube.head_bound H N (show 0 ≤ c*(b*h)^3 by positivity)) hm)
  apply Tube.absorb (Tube.finite H (Tube.inside H _ _)) hf
  intro k hk
  by_cases hn : k ∈ Tube.head H (3*c*h^3) K
  · exact Or.inr hn
  simp only [within,mem_iUnion] at hk
  obtain ⟨i,hi,hw⟩ := hk
  obtain ⟨_,_,hg⟩ := hloc k i (outer g hh hw) hn
  exact Or.inl ((Tube.head_iff H).mpr ⟨i,hi,outside_pass g hb hh hq hu (fun G => (hg G).1) hw⟩)

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
