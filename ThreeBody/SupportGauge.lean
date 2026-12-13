module

public import ThreeBody.Support

/-! # Endpoint comparison for possibly flat falls with regular endpoints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E} {R B : ℝ → Form}

namespace Support
variable (H : Support D T P R) (G : Support D T Q B)
include H

lemma tail_limit : Tendsto (tail P T) (𝓝[<] T) (𝓝 0) := by
  have hf := H.flow T (right_mem_Icc.mpr H.time.le)
  have hd := ((hf.dx.const_sub (P.x T)).norm_sq).add ((hf.dy.const_sub (P.y T)).norm_sq)
  simp only [sub_self,inner_zero_left,mul_zero,add_zero] at hd
  have hl := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE T)).neg
  rw [neg_zero] at hl
  apply hl.congr'
  filter_upwards with t
  simp only [slope_def_field,Pi.add_apply,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero,sub_zero,tail]
  rw [← div_neg,neg_sub]

def increment (R : ℝ → Form) (P : Path E) (T t : ℝ) :=
  gauge (R t) (P.x T) (P.y T) - gauge (R t) (P.x t) (P.y t)

include G
lemma small_change : Tendsto (increment R Q T) (𝓝[<] T) (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl : Tendsto (fun s => √(tail Q T s)) (𝓝[<] T) (𝓝 0) := by
    simpa only [sqrt_zero] using G.tail_limit.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [Ico_mem_nhdsLT H.time] with u hu
  rw [Real.dist_eq,sub_zero,increment]
  apply le_trans (gauge_difference (H.nonpos _ hu) _ _ _ _)
  apply sqrt_le_sqrt
  have hw := H.lower _ hu (Q.x T-Q.x u) (Q.y T-Q.y u)
  rw [neg_div] at hw
  exact neg_le.mp hw

theorem end_difference (hm : Match P T Q T) :
    Tendsto (fun u => P.radial u - (R u).Q (Q.x u) (Q.y u)) (𝓝[<] T) (𝓝 0) := by
  have hr : Tendsto P.radial (𝓝[<] T) (𝓝 (P.radial T)) :=
    (H.radial_deriv (right_mem_Icc.mpr H.time.le)).continuousAt.continuousWithinAt
  have ha : Tendsto (fun u => gauge (R u) (P.x u) (P.y u)) (𝓝[<] T)
      (𝓝 (√(-P.radial T))) := by
    apply hr.neg.sqrt.congr'
    filter_upwards [Ico_mem_nhdsLT H.time] with u hu
    rw [gauge,H.radial_form _ hu]
  have hb : Tendsto (fun u => gauge (R u) (Q.x u) (Q.y u)) (𝓝[<] T)
      (𝓝 (√(-P.radial T))) := by
    have hw := (ha.add (H.small_change H)).sub (H.small_change G)
    rw [add_zero,sub_zero] at hw
    apply hw.congr'
    filter_upwards with u
    unfold increment gauge
    rw [hm (R u)]
    ring
  have h := (hb.pow 2).sub (ha.pow 2)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [Ico_mem_nhdsLT H.time] with u hu
  rw [gauge_sq (H.nonpos _ hu),gauge_sq (H.nonpos _ hu),H.radial_form _ hu]
  ring

end Support

end ThreeBody.Brake
