module

public import ThreeBody.SpatialTubeLocalize

/-! # From the uniform error in velocity to a physical distance threshold -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable {H : Curve φ} {h ε : ℝ}

lemma allowance (g : Laws H c) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) :
    ∃ ε > (0:ℝ), (quadratic H+ε)*a^6 < quadratic H ∧
      quadratic H < (quadratic H-ε)*b^6 ∧ ε < quadratic H := by
  have hq := (quadratic_bounds H g.smooth).1
  have hl := mul_lt_of_lt_one_right hq (pow_lt_one₀ ha.le ha' (show 6 ≠ (0:ℕ) by decide))
  have hu := lt_mul_of_one_lt_right hq (one_lt_pow₀ hb (show 6 ≠ (0:ℕ) by decide))
  have ht := (hsmall.const_add (quadratic H)).mul_const (a^6)
  have hs := (hsmall.const_sub (quadratic H)).mul_const (b^6)
  rw [add_zero] at ht
  rw [sub_zero] at hs
  exact (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ (quadratic H+ε)*a^6 < quadratic H ∧
    quadratic H < (quadratic H-ε)*b^6 ∧ ε < quadratic H from
      (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and ((ht.eventually (gt_mem_nhds hl)).and
        ((hs.eventually (lt_mem_nhds hu)).and (hsmall.eventually (gt_mem_nhds hq))))).exists

lemma near_in (g : Laws H c) (hh : 0 < h) (he : 0 < ε)
    (hm : (quadratic H+ε)*a^6 < quadratic H)
    (hs : |k| ≤ 1/100)
    (hu : ∀ G : Sweep (φ k) k, closest G ≤ (quadratic H+ε)*(H.margin k)^2)
    (hk : k ∈ tube H (c*(a*h)^3)) : k ∈ close φ (level H c h) := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  obtain ⟨G⟩ := H.pull hs
  refine from_min G ((hu G).trans_lt ?_)
  have hw := pow_le_pow_left₀ (H.nonnegative k) (show H.margin k ≤ _ from hk) 2
  calc
    _ ≤ (quadratic H+ε)*(c*(a*h)^3)^2 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (quadratic H+ε)*a^6*(c^2*h^6) := by ring
    _ < quadratic H*(c^2*h^6) := mul_lt_mul_of_pos_right hm (by positivity)
    _ = level H c h := by unfold level;ring

lemma near_out (g : Laws H c) (hb : 1 < b) (hh : 0 < h) (he : ε < quadratic H)
    (hm : quadratic H < (quadratic H-ε)*b^6)
    (hl : ∀ G : Sweep (φ k) k, (quadratic H-ε)*(H.margin k)^2 ≤ closest G)
    (hk : k ∈ close φ (level H c h)) : k ∈ tube H (c*(b*h)^3) := by
  have hc := g.positive
  have hb' := zero_lt_one.trans hb
  have hq := sub_pos.mpr he
  obtain ⟨G,hG⟩ := to_min H hk
  change H.margin k ≤ _
  by_contra! hf
  refine hG.not_ge ?_
  calc
    level H c h = quadratic H*(c^2*h^6) := by unfold level;ring
    _ ≤ (quadratic H-ε)*b^6*(c^2*h^6) := mul_le_mul_of_nonneg_right hm.le (by positivity)
    _ = (quadratic H-ε)*(c*(b*h)^3)^2 := by ring
    _ ≤ (quadratic H-ε)*(H.margin k)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hf.le 2) hq.le
    _ ≤ _ := hl G

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
