module

public import ThreeBody.RayOrder

/-! # The central collinear configuration keeps its ratio -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Regular
variable (H : Regular M h T P)
include H

omit H in
lemma zero_bound (a p v z b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * (1+b+|v|) * (-(p^2+z^2)) ≤
      -(2*p*(a*(z+v*p/2))+2*z*(b*(a*p))) := by
  have h₁ := mul_nonneg ha.le (mul_nonneg (show 0 ≤ 1+b by positivity) (sq_nonneg (p-z)))
  have h₂ := mul_nonneg ha.le (mul_nonneg (abs_nonneg v) (sq_nonneg z))
  have h₃ := mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr (le_abs_self v)) (sq_nonneg p))
  linarith only [h₁,h₂,h₃]

lemma central (ha : W M (P.x 0) = 0) (ht : t ∈ Icc 0 T) : P.x t = P.x 0 := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [he]
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let f (u : ℝ) := -(P.p u^2 + W M (P.x u)^2)
  have hf : ContinuousOn f (Icc 0 t) :=
    (((H.pc.pow 2).add (H.Wc.pow 2)).neg).mono hi
  have hc : ContinuousOn (fun u => P.rate u * (1+dW M (P.x u)+|P.v u|)) (Icc 0 T) :=
    H.clock.mul ((continuousOn_const.add H.dWc).add H.radial.abs)
  have h : 0 ≤ f t := by
    apply factor_nonneg hp (hc.mono hi) hf (by simp [f,H.rest,ha])
    intro u hu
    have hw := hi (Ioo_subset_Icc_self hu)
    refine ⟨_,(((H.dp _ hw).pow 2).add ((H.dw hw).pow 2)).neg,?_⟩
    simp only [f,Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one]
    exact zero_bound _ _ _ _ _ (H.tick _ hw) (dW_pos M (H.inside _ hw))
  have hz : W M (P.x t) = 0 :=
    sq_eq_zero_iff.mp (by unfold f at h;linarith only [h,sq_nonneg (P.p t),sq_nonneg (W M (P.x t))])
  exact (W_increasing M).injOn (H.inside t ht) (H.inside 0 H.start) (hz.trans ha.symm)

lemma rightward (ha : 0 ≤ W M (P.x 0)) (ht : t ∈ Icc 0 T) : P.x 0 ≤ P.x t := by
  rcases ha.eq_or_lt with ha|ha
  · exact (H.central ha.symm ht).ge
  exact (H.rising ha).monotoneOn H.start ht ht.1

end Regular

end ThreeBody.Release.Cut
