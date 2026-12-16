module

public import ThreeBody.SpaceRarityFactors

/-! # Opposite signs away from the genuine transition -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Polynomial
variable {g : ℚ[X]}

/-- Below the physical transition, the other real root forces every
odd power times a coprime factor to take both signs, even on rationals. -/
lemma mixed_pos (hg : ¬thresholdPoly∣g) :
    ∃ q : ℚ, (q:ℝ)∈Ioo (59/100:ℝ) 2 ∧ 0<aeval (q:ℝ) thresholdPoly * aeval (q:ℝ) g := by
  let A := fun x : ℝ => aeval x thresholdPoly
  let B := fun x : ℝ => aeval x g
  have hA : Continuous A := thresholdPoly.continuous_aeval
  have hB : Continuous B := g.continuous_aeval
  have h₀ : 0<A (2/3) := conjugates.1
  have h₁ : A 1<0 := conjugates.2
  have hv : ∃ x∈Icc (2/3:ℝ) 1, 0<A x*B x := by
    by_cases ha : 0<B (2/3)
    · exact ⟨2/3,left_mem_Icc.mpr (by norm_num),mul_pos h₀ ha⟩
    by_cases hb : B 1<0
    · exact ⟨1,right_mem_Icc.mpr (by norm_num),mul_pos_of_neg_of_neg h₁ hb⟩
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show (2/3:ℝ)≤1 by norm_num)
      (hA.sub hB).continuousOn (show (0:ℝ)∈_ from
        ⟨sub_nonpos.mpr (h₁.le.trans (not_lt.mp hb)),sub_nonneg.mpr ((not_lt.mp ha).trans h₀.le)⟩)
    change A x-B x=0 at he
    have hz : A x≠0 := by
      intro hz
      exact coprime_value hg (show 0<x by linarith [hx.1]) hz ((sub_eq_zero.mp he).symm.trans hz)
    refine ⟨x,hx,?_⟩
    rw [←sub_eq_zero.mp he,←sq]
    exact sq_pos_of_ne_zero hz
  obtain ⟨x,hx,he⟩ := hv
  have hn : (Ioo (59/100:ℝ) 2 ∩ {w | 0<A w * B w}).Nonempty :=
    ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,he⟩
  exact Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo.inter (isOpen_lt continuous_const (hA.mul hB))) hn

lemma mixed_signs (hg : ¬thresholdPoly∣g) {n : ℕ} (hn : Odd n) :
    ∃ u v : ℚ, (u:ℝ)∈Ioo (59/100:ℝ) 2 ∧ (v:ℝ)∈Ioo (59/100:ℝ) 2 ∧
      0<aeval (u:ℝ) (thresholdPoly^n*g) ∧ aeval (v:ℝ) (thresholdPoly^n*g)<0 := by
  have hpos (f : ℚ[X]) (hf : ¬thresholdPoly∣f) :
      ∃ u : ℚ, (u:ℝ)∈Ioo (59/100:ℝ) 2 ∧ 0<aeval (u:ℝ) (thresholdPoly^n*f) := by
    obtain ⟨q,hq,he⟩ := mixed_pos hf
    refine ⟨q,hq,?_⟩
    rw [map_mul,map_pow,mul_pos_iff,hn.pow_pos_iff,hn.pow_neg_iff]
    exact mul_pos_iff.mp he
  obtain ⟨u,hu,ha⟩ := hpos g hg
  obtain ⟨v,hv,hb⟩ := hpos (-g) (by simpa only [dvd_neg] using hg)
  rw [mul_neg,map_neg,neg_pos] at hb
  exact ⟨u,v,hu,hv,ha,hb⟩

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
