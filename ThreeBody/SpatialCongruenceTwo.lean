module

public import ThreeBody.SpatialCongruenceRank

/-! # Two possible values at most for the remaining scalar -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection (Frame.send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

variable {S Z : Triple3}

/-- A strict intermediate value of the free scalar would require four
linearly independent vectors. This is where dimension three enters. -/
theorem no_middle (h : rows P V = rows Q W) (k : rows Q W = rows S Z)
    (h₁ : skew P V < skew Q W) (h₂ : skew Q W < skew S Z) : False := by
  obtain ⟨l,hq,i,hi⟩ := relation Q W
  have hleft := square_difference h l
  have hright := square_difference k l
  rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hleft
  rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub] at hright
  have hn : half P V Q W < 0 := by unfold half; linarith
  have hm : half Q W S Z < 0 := by unfold half; linarith
  have hz : slope l = 0 := by
    rcases lt_trichotomy (slope l) 0 with hn'|he|hp'
    · have ht := mul_pos_of_neg_of_neg hn' hm
      linarith only [ht,hright,sq_nonneg ‖mix S Z l‖]
    · exact he
    have ht := mul_neg_of_pos_of_neg hp' hn
    linarith only [ht,hleft,sq_nonneg ‖mix P V l‖]
  rw [hz,zero_mul,sq_eq_zero_iff,norm_eq_zero] at hleft
  exact hi (unique_relation h h₁.ne l hleft hq i)

/-- Among three spatial realizations of the same nine scalars, two have
identical Gram matrices. No independence or triangle inequalities are needed. -/
theorem two (h : rows P V = rows Q W) (k : rows Q W = rows S Z) :
    skew P V = skew Q W ∨ skew Q W = skew S Z ∨ skew P V = skew S Z := by
  have hk := h.trans k
  by_contra! hn
  obtain ⟨hu,hv,hw⟩ := hn
  rcases hu.lt_or_gt with ha|hb <;> rcases hv.lt_or_gt with hc|hd
  · exact no_middle h k ha hc
  · rcases hw.lt_or_gt with he|hf
    · exact no_middle hk k.symm he hd
    exact no_middle hk.symm h hf ha
  · rcases hw.lt_or_gt with he|hf
    · exact no_middle h.symm hk hb he
    exact no_middle k hk.symm hc hf
  exact no_middle k.symm h.symm hd hb

end ThreeBody.Space.Congruence
