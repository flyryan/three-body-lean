module

public import ThreeBody.TrialComparison

/-! # A finite change of time bounds the value of the new flight -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody
open Euler (Path)

namespace Dilation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {P Q : Path E} {T h c t : ℝ}
variable (L : Valid T h c) (H : Flight D (changed T h) P) (G : Flight D T Q)
include L H G

lemma raw_cont : ContinuousOn (raw D P Q T h c) (Icc 0 T) := by
  have hm : MapsTo (clock T h) (Icc 0 T) (Icc 0 (changed T h)) := by
    intro u hu
    rcases hu.1.eq_or_lt with h'|h'
    · rw [← h',clock_zero]
      exact left_mem_Icc.mpr L.positive.le
    exact Ioc_subset_Icc_self (L.maps ⟨h',hu.2⟩)
  have hc := (clock_cont T h).continuousOn (s := Icc 0 T)
  have hp := H.radial_cont.comp hc hm
  have hb : Continuous (base T h) := by unfold base; fun_prop
  have ha : Continuous (area T (Q.I T/T) (Q.h D T)) := by unfold area; fun_prop
  exact (((((continuousOn_const.mul (q_cont T h).continuousOn).mul G.radial_cont).sub
    (continuousOn_const.mul hb.continuousOn)).add (continuousOn_const.mul ha.continuousOn)).sub
      (continuousOn_const.mul hp)).add (continuousOn_const.mul hc)

lemma test_cont : ContinuousOn (test D P Q T h c) (Ioc 0 T) := by
  have hm : MapsTo (clock T h) (Ioc 0 T) (Ioc 0 (changed T h)) := fun _ h => L.maps h
  have hc := (clock_cont T h).continuousOn (s := Ioc 0 T)
  have hx := G.xc.mono Ioc_subset_Icc_self
  have hy := G.yc.mono Ioc_subset_Icc_self
  obtain ⟨ha,hb,hd⟩ := H.tensor_cont
  have hu : ContinuousOn (fun t => (P.tensor (clock T h t)).Q (Q.x t) (Q.y t)) (Ioc 0 T) :=
    ((((ha.comp hc hm).mul (hx.norm.pow 2)).add
      ((continuousOn_const.mul (hb.comp hc hm)).mul (hx.inner hy))).add
        ((hd.comp hc hm).mul (hy.norm.pow 2)))
  exact ((raw_cont L H G).mono Ioc_subset_Icc_self).sub
    (((q_cont T h).continuousOn.pow 4).mul hu)

lemma through_end : MonotoneOn (test D P Q T h c) (Ioc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (test_cont L H G)
  · rw [interior_Ioc]
    intro u hu
    exact (step_nonneg L H G hu).choose_spec.2.differentiableAt.differentiableWithinAt
  rw [interior_Ioc]
  intro u hu
  obtain ⟨d,hn,hd⟩ := step_nonneg L H G hu
  exact hd.deriv.symm ▸ hn

lemma left_bound (ht : t ∈ Ioo 0 T) :
    raw D P Q T h c t - q T h t^4*(2*Q.spent D T t/c^3) ≤ test D P Q T h c t := by
  have hm := L.interior ht
  have hc := pow_pos L.floor 3
  unfold test
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (H.fan.upper hm _ _).trans ?_
  change Q.I t/clock T h t ≤ _
  rw [div_le_div_iff₀ hm.1 hc]
  have hs := G.spent_nonneg (Ioo_subset_Icc_self ht)
  linarith only [mul_le_mul_of_nonneg_left (L.lower (Ioo_subset_Ioc_self ht)) hs,
    mul_le_mul_of_nonneg_right (G.initial_chord (Ioo_subset_Ioc_self ht)) hc.le]

/-- The trial error is nonnegative through the final time. No tensor
value is used at the initial singularity. -/
theorem nonnegative : 0 ≤ test D P Q T h c T := by
  have hr := cont_right G.time (raw_cont L H G)
  have hz : raw D P Q T h c 0 = 0 := by
    simp [raw,G.radial_zero,H.radial_zero]
  rw [hz] at hr
  have hq := (q_cont T h).continuousWithinAt (s := Ioi 0) (x := 0)
  have hv := hr.sub ((hq.tendsto.pow 4).mul ((G.spent_start.const_mul 2).div_const (c^3)))
  simp only [mul_zero,zero_div,sub_zero] at hv
  apply le_of_tendsto hv
  filter_upwards [Ioo_mem_nhdsGT G.time] with u hu
  exact (left_bound L H G hu).trans (through_end L H G (Ioo_subset_Ioc_self hu)
    (right_mem_Ioc.mpr G.time) hu.2.le)

def coefficient (T j e c h : ℝ) := j/c + e*T*(1+h/4-1/(3*c))

omit H G in
lemma estimate {d f a e j : ℝ}
    (hb : 0 ≤ 4*1*d - 6*e*base T h T + 4*rate T h^2/c*area T j e T -
      3*f + 6*a*changed T h - 1^4*f) :
    (2*f-3*a*changed T h) - (2*d-3*e*T) + e*(changed T h-T) ≤
      h^2*coefficient T j e c h := by
  have ht := L.time
  have hc := L.floor
  rw [base_end ht] at hb
  unfold area rate changed step at hb
  unfold coefficient changed step
  field_simp at hb ⊢
  linarith only [hb]

/-- An upper bound at any rescaled duration, including shorter trips.
In particular it gives a quadratic error estimate for the tangent to
the action as a function of the prescribed duration. -/
theorem trial (hx : Q.x T = P.x (changed T h)) (hy : Q.y T = P.y (changed T h)) :
    P.valueAt D (changed T h) - Q.valueAt D T + Q.h D T*(changed T h-T) ≤
      h^2*coefficient T (Q.I T/T) (Q.h D T) c h := by
  have hh := nonnegative L H G
  unfold test raw at hh
  rw [clock_end L.time,q_end L.time,hx,hy,H.radial_form] at hh
  exact estimate L hh

end Dilation
end ThreeBody
