module

public import ThreeBody.ObliqueSignLimit

/-! # The exact multiplier and its first-order replacement -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma X_err : Tendsto (fun i => (endX (p i) s - s*(p i).C 0) / (p i).ε) L (𝓝 0) :=
  A.cubic (D := margin s K Tmax * Tmax) (A.stable.mono fun _ N => N.X_control)

lemma Y_err : Tendsto (fun i => (endY (p i) s - s) / (p i).ε) L (𝓝 0) :=
  A.cubic (D := sineCap s K Tmax) (A.stable.mono fun _ N => N.Y_control)

lemma D_err : Tendsto (fun i => endD (p i) s / (p i).ε) L (𝓝 0) :=
  A.cubic (D := 4*K^2*Tmax) (A.stable.mono fun _ N => N.D_control)

lemma H_err : Tendsto (fun i => lastH (p i) / (p i).ε) L (𝓝 0) :=
  A.cubic (D := spinCap K Tmax) (A.stable.mono fun _ N => N.H_control)

lemma signed_X_err :
    Tendsto (fun i => side (p i) * ((endX (p i) s - s*(p i).C 0) / (p i).ε)) L (𝓝 0) := by
  have ht := A.X_err.zero_mul_isBoundedUnder_le (g := fun i => side (p i)) (by
    refine ⟨1,?_⟩
    change ∀ᶠ i in L, ‖side (p i)‖ ≤ 1
    filter_upwards [A.stable] with i N
    exact (Real.norm_eq_abs _).trans_le N.side_bound)
  exact ht.congr' (Eventually.of_forall fun _ => mul_comm _ _)

lemma divisor_err :
    Tendsto (fun i => (divisor (p i) s - s^2) / (p i).ε) L (𝓝 0) := by
  have ht := (A.remove_scale A.Y_err).const_add s
  simp only [add_sub_cancel,add_zero] at ht
  have hu := (A.Y_err.mul (ht.add_const s)).add
    ((A.H_err.mul (A.remove_scale A.H_err)).mul ((A.remove_scale A.D_err).const_sub (2*s)))
  simp only [zero_mul,zero_add] at hu
  apply hu.congr'
  filter_upwards with i
  unfold divisor
  ring

lemma divisor_lim : Tendsto (fun i => divisor (p i) s) L (𝓝 (s^2)) := by
  have hv := (A.remove_scale A.divisor_err).add_const (s^2)
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards with i
  ring

end Window

namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

lemma numerator_lim :
    Tendsto (fun i => s + side (p i) * endX (p i) s) L (𝓝 (s*(1+|c|))) := by
  have hv := (A.signed_X_err.mul A.thin).add
    ((A.mismatch_zero.add A.initial.abs).const_mul s)
  rw [zero_mul,zero_add,zero_add] at hv
  have ht := hv.const_add s
  rw [show s+s*|c|=s*(1+|c|) by ring] at ht
  apply ht.congr'
  filter_upwards [A.thin_pos] with i hi
  unfold mismatch
  field_simp
  ring

lemma multiplier_lim :
    Tendsto (fun i => multiplier (p i) s) L (𝓝 ((1+|c|)/s)) := by
  have hs := A.strength
  have hh := A.numerator_lim.div A.divisor_lim (pow_ne_zero 2 hs.ne')
  rw [show s*(1+|c|)/s^2 = (1+|c|)/s by field_simp] at hh
  exact hh

lemma weighted_multiplier :
    Tendsto (fun i => torque (p i) * ((multiplier (p i) s - (1+|(p i).C 0|)/s) / (p i).ε))
      L (𝓝 0) := by
  have hs := A.strength
  have hv := (((A.torque_lim.mul A.signed_X_err).const_mul s).add
    (A.weighted_sign.const_mul (s^2))).sub
      ((A.torque_lim.mul (A.initial.abs.const_add 1)).mul A.divisor_err)
  have ht := hv.div (A.divisor_lim.const_mul s) (by positivity)
  simp only [mul_zero,zero_add,sub_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [A.thin_pos,A.divisor_lim.eventually (lt_mem_nhds (sq_pos_of_pos hs))]
    with i he hd
  have hp : 0 < divisor (p i) s := hd
  rw [Pi.div_apply]
  unfold multiplier mismatch
  field_simp
  ring

lemma weighted_root :
    Tendsto (fun i => torque (p i) * ((√(multiplier (p i) s) - √((1+|(p i).C 0|)/s)) /
      (p i).ε)) L (𝓝 0) := by
  have hs := A.strength
  have hp : 0 < (1+|c|)/s := by positivity
  have hu := A.multiplier_lim.sqrt.add ((A.initial.abs.const_add 1).div_const s).sqrt
  have hv := A.weighted_multiplier.div hu (by positivity)
  rw [zero_div] at hv
  apply hv.congr'
  filter_upwards [A.thin_pos,A.multiplier_lim.eventually (lt_mem_nhds hp)] with i he hm
  have hg : 0 < multiplier (p i) s := hm
  have hn : 0 < (1+|(p i).C 0|)/s := by positivity
  rw [Pi.div_apply,div_eq_iff (by positivity)]
  rw [show multiplier (p i) s - (1+|(p i).C 0|)/s =
    (√(multiplier (p i) s) - √((1+|(p i).C 0|)/s)) *
    (√(multiplier (p i) s) + √((1+|(p i).C 0|)/s)) by
      linear_combination -Real.sq_sqrt hg.le + Real.sq_sqrt hn.le]
  ring

end Angle

end ThreeBody.Release.Oblique
