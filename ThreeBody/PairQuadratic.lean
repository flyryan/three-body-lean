module

public import ThreeBody.PairExpansion

/-! # Evaluation of the quadratic torque along the whole interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

def Sample.residual (D : Sample M) (t : ℝ) :=
  thirdGM M * (terms (share M) (D.P.x t) (normalized D.P t)
    (D.motion.a t) (D.shrink t) (D.ε * D.displacement t) -
    quadraticTerm (share M) (D.motion.a t))

lemma Sample.residual_eq (D : Sample M) (ht : t ∈ Ioo 0 D.T) :
    D.motion.g t - 3 * thirdGM M -
      thirdGM M * linearTerm (share M) (D.motion.a t) * D.ε -
      thirdGM M * quadraticTerm (share M) (D.motion.a t) * D.ε^2 =
        D.residual t * D.ε^2 := by
  have hi := Ioo_subset_Icc_self ht
  have he : D.P.x t * normalized D.P t = D.ε * D.motion.a t := by
    simp only [Sample.ε,Sample.motion,pair,normalized,gap]
    ring
  have hq : 1 - normalized D.P t = D.ε * D.shrink t := (mul_div_cancel₀ _ D.pos.ne').symm
  have hv : D.shrink t = share M * (1-D.motion.a t) + D.ε * (D.ε * D.displacement t) := by
    rw [D.shrink_eq,pow_two,mul_assoc]
  have hg : D.motion.g t = torque M (D.P.x t) (normalized D.P t) := rfl
  rw [hg,terms_eq M (D.fall.inside _ hi).2 (D.fall.span_pos hi) he hq hv,residual]
  ring

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M} {z : ι → ℝ}

lemma terms_limit {x y v q w : ι → ℝ} (b : ℝ)
    (hx : Tendsto x L (𝓝 0)) (hy : Tendsto y L (𝓝 1))
    (ha : Tendsto w L (𝓝 a)) (hq : Tendsto q L (𝓝 (b*(1-a)))) (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun i => terms b (x i) (y i) (w i) (q i) (v i) - quadraticTerm b (w i))
      L (𝓝 0) := by
  let f (z : ℝ × ℝ × ℝ × ℝ × ℝ) :=
    terms b z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 - quadraticTerm b z.2.2.1
  have hc : ContinuousAt f (0,1,a,b*(1-a),0) := by
    unfold f terms cubicTail fourthTail angularTail quadraticTerm
    fun_prop (disch := norm_num)
  have h := hc.tendsto.comp (hx.prodMk_nhds
    (hy.prodMk_nhds (ha.prodMk_nhds (hq.prodMk_nhds hv))))
  have he : f (0,1,a,b*(1-a),0) = 0 := sub_eq_zero.mpr (terms_at b a)
  rw [he] at h
  exact h

namespace Thin
variable (H : Thin L D)
include H

lemma residual_limit (hz : ∀ i, z i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => (D i).residual (z i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, z i ∈ Ioo 0 (D i).motion.T := Eventually.of_forall hz
  apply H.family.by_gap hh
  intro l hl a _ ha
  have hr : Thin l D := H.small.mono_left hl
  have ht : ∀ᶠ i in l, z i ∈ Icc 0 (D i).T :=
    Eventually.of_forall fun i => Ioo_subset_Icc_self (hz i)
  have hx := hr.along (f := fun z => z.2.1) (by fun_prop) rfl ht
  have hy := hr.along (f := fun z => z.2.2) (by fun_prop) rfl ht
  have he := (terms_limit (share M) hx hy ha (hr.shrink_limit hz ha)
    (hr.displacement_small hz)).const_mul (thirdGM M)
  rw [mul_zero] at he
  exact he

theorem expansion (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, Power.Expansion (D i).motion (thirdGM M) (share M) d := by
  have hh := test_uniform (D := D) (f := fun i => (D i).residual)
    (fun _ hz => H.residual_limit hz) hd
  filter_upwards [hh] with i hi
  intro t ht
  change |(D i).motion.g t - 3 * thirdGM M -
    thirdGM M * linearTerm (share M) ((D i).motion.a t) * (D i).ε -
    thirdGM M * quadraticTerm (share M) ((D i).motion.a t) * (D i).ε^2| ≤ d*(D i).ε^2
  rw [(D i).residual_eq ht,abs_mul,abs_of_nonneg (sq_nonneg (D i).ε)]
  exact mul_le_mul_of_nonneg_right (hi t ht) (sq_nonneg _)

end Thin

end ThreeBody.Release.EndGap
