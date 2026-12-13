module

public import ThreeBody.PairSpan

/-! # Uniform control of the outer displacement through first focus -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M} {z : ι → ℝ}

lemma test_uniform {f : ι → ℝ → ℝ}
    (h : ∀ z : ι → ℝ, (∀ i, z i ∈ Ioo 0 (D i).T) → Tendsto (fun i => f i (z i)) L (𝓝 0))
    (hd : 0 < d) : ∀ᶠ i in L, ∀ t ∈ Ioo 0 (D i).T, |f i t| ≤ d := by
  classical
  let bad (i) := ∃ t ∈ Ioo 0 (D i).T, d < |f i t|
  let z (i) := if hi : bad i then hi.choose else (D i).T / 2
  have hz (i) : z i ∈ Ioo 0 (D i).T := by
    unfold z
    split
    · next hi => exact hi.choose_spec.1
    exact ⟨half_pos (D i).fall.time,half_lt_self (D i).fall.time⟩
  filter_upwards [Metric.tendsto_nhds.mp (h z hz) d hd] with i hi
  rw [Real.dist_eq,sub_zero] at hi
  intro t ht
  by_contra! hn
  have hb : bad i := ⟨t,ht,hn⟩
  rw [show z i = hb.choose from dite_eq_left hb] at hi
  exact hi.not_ge hb.choose_spec.2.le

namespace Thin
variable (H : Thin L D)
include H

lemma displacement_small (hz : ∀ i, z i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => (D i).ε * (D i).displacement (z i)) L (𝓝 0) := by
  choose u hu hf using fun i => (D i).sampled (Ioo_subset_Ioc_self (hz i))
  have hc : ∀ᶠ i in L, u i ∈ Icc 0 (D i).T :=
    Eventually.of_forall fun i => ⟨(hu i).1.le,(hu i).2.le.trans (hz i).2.le⟩
  have h₀ := H.small.mul (H.field hc)
  have hi := (h₀.mul (H.duration.pow 2)).div_const 2
  rw [zero_mul,zero_mul,zero_div] at hi
  apply tendsto_const_nhds.squeeze' hi
  · filter_upwards [(H.field hc).eventually (lt_mem_nhds (mul_pos M.grav M.total_pos))] with i he
    rw [hf i]
    have := (D i).pos
    positivity
  filter_upwards [(H.field hc).eventually (lt_mem_nhds (mul_pos M.grav M.total_pos))] with i he
  rw [hf i,mul_div_assoc',← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hz i).1.le (hz i).2.le _) (mul_pos (D i).pos he).le) (by norm_num)

lemma shrink_limit (hz : ∀ i, z i ∈ Ioo 0 (D i).T)
    (ha : Tendsto (fun i => (D i).motion.a (z i)) L (𝓝 a)) :
    Tendsto (fun i => (D i).shrink (z i)) L (𝓝 (share M * (1-a))) := by
  have hs := ((ha.const_sub 1).const_mul (share M)).add (H.small.mul (H.displacement_small hz))
  rw [zero_mul,add_zero] at hs
  apply hs.congr
  intro i
  rw [Sample.shrink_eq,pow_two,mul_assoc]

end Thin

end ThreeBody.Release.EndGap
