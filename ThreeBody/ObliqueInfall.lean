module

public import ThreeBody.ObliqueSpinDecay

/-! # Inward acceleration and a kinetic lower bound for a binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Stable
variable (N : Stable P s K Tmax)
include N
variable (hb : P.a P.T = 0) (hε : (fallCap K Tmax * P.ε^3)^2 < s/4)
include hb hε

lemma accel (ht : t ∈ Ioo 0 P.T) :
    s / (2*P.a t ^ 2) ≤
      s / P.a t ^ 2 - P.H t ^ 2 / P.a t ^ 3 + P.ε ^ 3 * P.f t * P.a t := by
  have hi := Ioo_subset_Ico_self ht
  have ha := N.gap _ hi
  have hu := N.gap_le_one hi
  have hs := N.strength
  have hF : |P.ε ^ 3 * P.f t * P.a t ^ 3| < s/8 := by
    have hz := N.a_bound ht
    have hv := prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le
      (N.force _ ht)) (prod_bound (prod_bound hz hz) hz)
    rw [show P.a t * P.a t * P.a t = P.a t ^ 3 by ring,
      show P.ε^3*K*(K*K*K) = P.ε^3*K^4 by ring] at hv
    exact hv.trans_lt N.smallForce
  have hH : P.H t ^ 2 / P.a t ≤ s/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (N.binary_spin hb hi) 2
    rw [sq_abs, mul_pow] at hh
    apply (div_le_iff₀ ha).mpr
    refine hh.trans (mul_le_mul hε.le ?_ (sq_nonneg _) (by positivity))
    rw [← pow_mul,show 2*2 = 3+1 by rfl,pow_succ]
    exact mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le hu)
  have h : s/2 ≤ s-P.H t^2/P.a t + P.ε^3*P.f t*P.a t^3 := by
    linarith only [hs,hH,(abs_lt.mp hF).1]
  convert! div_le_div_of_nonneg_right h (sq_nonneg (P.a t)) using 1 <;> field_simp

lemma binary_inward (ht : t ∈ Ioo 0 P.T) : 0 < P.u t := by
  have hm : StrictMonoOn P.u (Ico 0 P.T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) N.uc
    rw [interior_Ico]
    intro x hx
    rw [(N.du x hx).deriv]
    have := N.gap _ (Ioo_subset_Ico_self hx)
    have := N.strength
    exact lt_of_lt_of_le (by positivity) (N.accel hb hε hx)
  rw [← N.rest]
  exact hm N.start (Ioo_subset_Ico_self ht) ht.1

lemma strict_fall : StrictAntiOn P.a (Icc 0 P.T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) N.ac
  rw [interior_Icc]
  intro x hx
  rw [(N.da x hx).deriv]
  exact neg_lt_zero.mpr (N.binary_inward hb hε hx)

lemma kinetic_lower (ht : t ∈ Ioo 0 P.T) : s * (1 - P.a t) / P.a t ≤ P.u t ^ 2 := by
  let D (x : ℝ) := P.u x ^ 2 - s * (1 - P.a x) / P.a x
  have ha := N.ac.mono Ico_subset_Icc_self
  have hc : ContinuousOn D (Ico 0 P.T) := (N.uc.pow 2).sub
    ((continuousOn_const.mul (continuousOn_const.sub ha)).div ha fun _ h => (N.gap _ h).ne')
  have hd (x : ℝ) (hx : x ∈ Ioo 0 P.T) : HasDerivAt D
      (2 * P.u x * ((s / P.a x ^ 2 - P.H x ^ 2 / P.a x ^ 3 + P.ε ^ 3 * P.f x * P.a x) -
        s / (2 * P.a x^2))) x := by
    have hp := N.gap _ (Ioo_subset_Ico_self hx)
    convert! ((N.du x hx).pow 2).sub
      ((((N.da x hx).const_sub 1).const_mul s).div (N.da x hx) hp.ne') using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn D (Ico 0 P.T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hc
    · rw [interior_Ico]
      exact fun _ h => (hd _ h).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro x hx
    rw [(hd _ hx).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (N.approach (Ioo_subset_Ico_self hx)))
      (sub_nonneg.mpr (N.accel hb hε hx))
  have hh := hm N.start (Ioo_subset_Ico_self ht) ht.1.le
  have h₀ : D 0 = 0 := by simp [D,N.unit,N.rest]
  exact sub_nonneg.mp (h₀.symm.trans_le hh)

end Stable

end ThreeBody.Release.Oblique
