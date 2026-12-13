module

public import ThreeBody.RayLead
public import ThreeBody.RayWronskian

/-! # A strictly positive terminal comparison rules out the reversed focus order -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Match
variable (D : Match M h T S P Q)

lemma delta_deriv (ht : t ∈ Ioo 0 S) :
    HasDerivAt D.delta
      (D.multiplier t * D.delta t + Q.rate t * ((1-(Q.p t/P.p (D.sync t))^2) *
        Focus.lead M P T (D.sync t)*Y Q S t)) t := by
  have hw := Ioo_subset_Ico_self ht
  have hu := Ioo_subset_Icc_self ht
  have hy := D.synced_deriv ht (D.first.dY (D.before hw))
  have ha := D.synced_deriv ht (D.first.dEta (D.before hw))
  have hp := D.synced_deriv ht (D.first.dp _ (D.domain _ hu))
  have hz := D.second.dY hw
  have hb := D.second.dEta hw
  have hq := D.second.dp _ hu
  have hd := ((ha.mul hq).mul hz).sub ((hp.mul hy).mul hb)
  convert! hd using 1
  simp only [multiplier,delta,Focus.lead,Pi.mul_apply,D.same t hu]
  exact (delta_formula M (Q.rate t) (Q.x t) (P.p (D.sync t)) (P.v (D.sync t))
    (Y P T (D.sync t)) (eta P T (D.sync t)) (correction M P T (D.sync t))
    (Q.p t) (Q.v t) (Y Q S t) (eta Q S t) (correction M Q S t) (D.speed hu)).symm

theorem positive : 0 < D.delta S := by
  have hd : D.delta 0 = 0 := by simp [delta,D.second.rest,D.second.eta_start]
  apply factor_positive D.second.time D.mult_cont D.delta_cont hd.ge
  intro t ht
  have hi := Ioo_subset_Ico_self ht
  have hc := Ioo_subset_Icc_self ht
  have hh := D.first.lead_positive D.right
    (show D.sync t ∈ Ioc 0 T from ⟨D.after hc,(D.domain _ hc).2⟩)
  have hm := D.second.p_positive D.other (Ioo_subset_Ioc_self ht)
  have hr := D.speed hc
  have hq := (div_lt_one hr).mpr (D.speed_order hi)
  have hw := sub_pos.mpr (pow_lt_one₀ (div_pos hm hr).le hq (by decide : 2 ≠ 0))
  exact ⟨_,D.delta_deriv ht,lt_add_of_pos_right _ (mul_pos (D.second.tick _ hc)
    (mul_pos (mul_pos hw hh) (D.second.Y_pos hi)))⟩

include D in
theorem impossible : False := by
  have hy : Y Q S S = 0 := by simp [Y]
  have he : eta Q S S = 1 := by rw [eta,hy,sub_zero]
  have hh := D.positive
  rw [delta,hy,he,mul_zero,mul_one] at hh
  exact hh.not_ge (sub_nonpos.mpr (mul_nonneg (D.speed D.second.finish).le
    (D.first.Y_nonneg (D.domain _ D.second.finish))))

end Match

end ThreeBody.Release.Cut
