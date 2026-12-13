module

public import ThreeBody.EscapeReal

/-! # Two exact first integrals in regularized time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

lemma sep_sq (x y : ℝ) : sep x y ^ 2 = y^2+x^4/4 := Real.sq_sqrt (by positivity)

lemma sep_start : sep 1 0 = 1/2 := by
  have hs : 0 ≤ sep 1 0 := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hs (by norm_num)).mp
  rw [sep_sq]
  norm_num

namespace Reference
variable (H : Reference a b Y Q h T)
include H

lemma dsep (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun r => sep (a r) (Y r))
      ((2*Y t*(a t^2*Q t)+a t^3*b t)/(2*sep (a t) (Y t))) t := by
  have hp := H.pos _ ht
  have hD : Y t^2 + a t^4/4 ≠ 0 := by
    rw [← sep_sq]
    exact (sq_pos_of_pos hp).ne'
  convert! (((H.dY _ ht).pow 2).add (((H.da _ ht).pow 4).div_const 4)).sqrt hD using 1
  norm_num [sep]
  ring

lemma shell (ht : t ∈ Icc 0 T) : b t^2 = 1 + h t*a t^2 := by
  let f (u : ℝ) := b u^2 - h u*a u^2
  have hh : f t = f 0 := by
    apply preserved ht.1
    intro u hu
    have hr := Icc_subset_Icc_right ht.2 hu
    have hp := H.pos _ hr
    convert! ((H.db _ hr).pow 2).sub ((H.dh _ hr).mul ((H.da _ hr).pow 2)) using 1
    norm_num
    field_simp
    ring
  unfold f at hh
  rw [H.a0,H.b0,H.h0] at hh
  linarith only [hh]

lemma energy (ht : t ∈ Icc 0 T) :
    h t + Q t^2/3 - 2/sep (a t) (Y t) = -71/1200 := by
  let f (u : ℝ) := h u + Q u^2/3 - 2/sep (a u) (Y u)
  have hh : f t = f 0 := by
    apply preserved ht.1
    intro u hu
    have hr := Icc_subset_Icc_right ht.2 hu
    have hp := H.pos _ hr
    convert! ((H.dh _ hr).add (((H.dQ _ hr).pow 2).div_const 3)).sub
      ((hasDerivAt_const u (2:ℝ)).div (H.dsep hr) hp.ne') using 1
    norm_num
    field_simp
    ring
  change f t = _
  rw [hh]
  norm_num [f,H.a0,H.Y0,H.Q0,H.h0,sep_start]

lemma Qc : ContinuousOn Q (Icc 0 T) :=
  fun _ h => (H.dQ _ h).continuousAt.continuousWithinAt

lemma Yc : ContinuousOn Y (Icc 0 T) :=
  fun _ h => (H.dY _ h).continuousAt.continuousWithinAt

end Reference

end ThreeBody.Release.Escape
