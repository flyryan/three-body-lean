module

public import ThreeBody.PairTorque

/-! # The two radial equations and monotonicity of the span -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

namespace EndFall
variable (H : EndFall M h T P)
include H

lemma small : 0 < P.x 0 := (H.inside _ H.start).1

lemma span_pos (ht : t ∈ Icc 0 T) : 0 < normalized P t := mul_pos H.small (H.rp _ ht)

lemma gap_pos (ht : t ∈ Icc 0 T) : 0 < gap P t := mul_pos (H.rp _ ht) (H.inside _ ht).1

lemma span_start : normalized P 0 = 1 := (mul_comm _ _).trans H.unit

lemma v_nonneg (ht : t ∈ Icc 0 T) : 0 ≤ P.v t := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,H.still]
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun u => -(P.rate u * P.v u)/2) (Icc 0 T) :=
    (H.clock.mul H.radial).neg.div_const _
  apply factor_nonneg hp (hc.mono hi) (H.radial.mono hi) H.still.ge
  intro u hu
  have hw := hi (Ioo_subset_Icc_self hu)
  refine ⟨_,H.dv u hw,?_⟩
  linarith only [mul_pos (H.tick _ hw) (g_pos M (P.x u))]

theorem shrinking : AntitoneOn P.r (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) H.radius
  · rw [interior_Icc]
    exact fun t ht => (H.dr _ (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  have hi := Ioo_subset_Icc_self ht
  rw [(H.dr _ hi).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (H.v_nonneg hi)) (sqrt_nonneg _)

lemma inward_nonneg (hw : W M (P.x 0) < 0) (ht : t ∈ Icc 0 T) : 0 ≤ inward P t := by
  have hp : P.p t ≤ 0 := by
    rcases ht.1.eq_or_lt with he|ha
    · rw [← he,H.rest]
    have h₀ : 0 < W (Cut.swap M) ((Cut.mirror P).x 0) := by
      change 0 < W _ (1-P.x 0)
      rw [W_swap]
      exact neg_pos.mpr hw
    exact (neg_pos.mp (H.toRegular.mirror.p_positive h₀ ⟨ha,ht.2⟩)).le
  exact div_nonneg (sub_nonneg.mpr (hp.trans
    (mul_nonneg (H.inside t ht).1.le (H.v_nonneg ht)))) (sqrt_nonneg _)

lemma root (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => √(P.r t)) (-P.v t / (2*P.r t)) t := by
  have hr := H.rp t ht
  have hs := sqrt_pos.mpr hr
  convert! (H.dr _ ht).sqrt hr.ne' using 1
  field_simp
  rw [sq_sqrt hr.le]

lemma da (ht : t ∈ Icc 0 T) : HasDerivAt (gap P) (-inward P t) t := by
  have hr := H.rp _ ht
  have hs := sqrt_pos.mpr hr
  convert! (H.dr _ ht).mul (H.dx _ ht) using 1
  rw [H.freq t ht]
  unfold inward
  field_simp
  ring

lemma du (ht : t ∈ Icc 0 T) :
    HasDerivAt (inward P) (pull M (P.x t) / gap P t ^ 2) t := by
  have hr := H.rp _ ht
  have hs := sqrt_pos.mpr hr
  convert! (((H.dx _ ht).mul (H.dv _ ht)).sub (H.dp _ ht)).div (H.root ht) hs.ne' using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  unfold gap
  rw [mul_pow,mul_comm (P.r t ^ 2),div_mul_eq_div_div,← pull_eq M (H.inside _ ht),H.freq t ht]
  field_simp
  rw [sq_sqrt hr.le]
  ring

end EndFall

end ThreeBody.Release.EndGap
