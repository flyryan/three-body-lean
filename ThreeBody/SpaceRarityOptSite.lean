module

public import ThreeBody.SpaceRarityOptTangent

/-! # Exact feasibility and improvement using a constant auxiliary parameter pair -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

structure Site (r t d : ℝ) : Prop where
  region : Hot t d
  mass : r∈Icc (94/100:ℝ) 1
  equation : firstForm r t d=0
  admissible : ∀ w : ℝ, 29/100≤w → w≤36/100 → 0≤secondForm r w t d

lemma at_room (hk : 1<k) (hr : 94006/100000≤r) (j : Room k r t) : Site r t (k*t) := by
  have hp : 0<r := by linarith only [hr]
  obtain ⟨h,he,hs⟩ := room_price hk hp j
  refine ⟨hot hk hr j,⟨by linarith only [hr],(limited hk ⟨_,j⟩).le⟩,?_,?_⟩
  · rw [test_eq]
    exact h.root_test j
  intro w hw _
  rw [←he]
  exact necessary h hs (by linarith only [hw])

lemma Site.room (p : Site r t d) : Room (d/t) r t := by
  have h := p.region.strip
  have hr : 0<r := by linarith only [p.mass.1]
  have he : test (d/t) r t=0 := by rw [←test_eq,p.region.angle,p.equation]
  obtain ⟨g,hg⟩ := h.evaluation hr p.mass.2 he
  have v := h.domain g.root
  have hq := (v.pressure_eq g).trans hg
  obtain ⟨hl,hu⟩ := normal_bounds p.region p.mass
  have hi := p.admissible _ hl hu
  have hi' : 0≤secondForm (pressureAt (d/t) t) (radical (d/t) t) t (d/t*t) := by
    rw [←normal_eval v,hq,p.region.angle]
    exact hi
  rw [exact_normal v] at hi'
  have hh := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hi' (positive_factor v))
    (mul_pos (show (0:ℝ)<2 by norm_num) v.span_pos)
  rw [←hq]
  exact v.room hh

lemma end_negative (h : Hot t d) : firstForm 1 t d<0 := by
  have hw : width 1 t d<0 := by
    have ht := h.pos
    have hu := mul_le_mul_of_nonneg_right h.right ht.le
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul h.right h.high ht.le (by norm_num)) ht.le
    unfold width
    linarith only [ht,hu,hv,sq_nonneg t]
  have hp := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (show (0:ℝ)<278784 by norm_num) hw) h.pos)
    (pow_pos (span_pos h) 3)
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos hp (divisor_pos h)).trans_le
    (mul_nonneg (by norm_num) (sq_nonneg _)))

theorem improve (h : Hot t d) (hr : r∈Icc (94/100:ℝ) 1) (he : 0<firstForm r t d)
    (hs : ∀ s∈Icc r (1:ℝ), ∀ w : ℝ, 29/100≤w → w≤36/100 → 0≤secondForm s w t d) :
    ∃ s>r, Site s t d := by
  have hc : Continuous (fun s => firstForm s t d) := by
    unfold firstForm width weight
    fun_prop
  obtain ⟨s,hj,hf⟩ := intermediate_value_Icc' hr.2 hc.continuousOn
    (show (0:ℝ)∈Icc _ _ from ⟨(end_negative h).le,he.le⟩)
  exact ⟨s,hj.1.lt_of_ne (fun h₁ => he.ne' (h₁.symm ▸ hf)),h,⟨hr.1.trans hj.1,hj.2⟩,hf,hs s hj⟩

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
