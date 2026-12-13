module

public import ThreeBody.ObliqueAlgebra

/-! # Uniform errors when the orientation differs from the initial side -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def mismatch (P : Track) := side P * P.C 0 - |P.C 0|

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma mismatch_or_small :
    ∀ᶠ i in L, mismatch (p i) = 0 ∨ |(p i).C 0| ≤ width lam M K / lam * (p i).ε := by
  have hk := A.bound
  have hl := A.grav
  have hw : 0 < width lam M K / lam := by unfold width; positivity
  filter_upwards [A.band,A.exterior] with i N he
  by_cases hp : width lam M K / lam ≤ (p i).C 0 / (p i).ε
  · obtain ⟨ha,hc⟩ := he.1 hp
    have hh := (div_pos_iff_of_pos_right N.small).mp (hw.trans_le hp)
    left
    rw [mismatch,side,ite_eq_left ha,hc,one_mul,abs_of_pos hh,sub_self]
  by_cases hn : (p i).C 0 / (p i).ε ≤ -(width lam M K / lam)
  · obtain ⟨ha,hc⟩ := he.2 hn
    have hh := (div_lt_iff₀ N.small).mp (hn.trans_lt (neg_lt_zero.mpr hw))
    rw [zero_mul] at hh
    left
    rw [mismatch,side,ite_eq_left ha,hc,neg_one_mul,abs_of_neg hh,sub_self]
  right
  rw [← div_le_iff₀ N.small,← abs_of_pos N.small,← abs_div,abs_le]
  exact ⟨(lt_of_not_ge hn).le,(lt_of_not_ge hp).le⟩

lemma mismatch_bound :
    ∀ᶠ i in L, |mismatch (p i) / (p i).ε| ≤ 2 * (width lam M K / lam) := by
  have hk := A.bound
  have hl := A.grav
  filter_upwards [A.stable,A.mismatch_or_small] with i N hi
  rcases hi with h | h
  · rw [h,zero_div,abs_zero]
    unfold width
    positivity
  rw [abs_div,abs_of_pos N.small,div_le_iff₀ N.small,mismatch]
  apply (abs_sub _ _).trans
  rw [abs_abs]
  exact (add_le_add (unit_left N.side_bound h) h).trans_eq (by ring)

lemma mismatch_zero : Tendsto (fun i => mismatch (p i)) L (𝓝 0) := by
  have ht := A.thin.const_mul (2*(width lam M K/lam))
  rw [mul_zero] at ht
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.mismatch_bound,A.thin_pos] with i hi hp
  rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hi

end Window

namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

lemma weighted_sign :
    Tendsto (fun i => torque (p i) * (mismatch (p i) / (p i).ε)) L (𝓝 0) := by
  by_cases hc : c = 0
  · have ht := A.torque_lim
    rw [hc,mul_zero] at ht
    apply ht.zero_mul_isBoundedUnder_le
    refine ⟨2 * (width lam M K / lam),?_⟩
    change ∀ᶠ i in L, ‖mismatch (p i) / (p i).ε‖ ≤ 2 * (width lam M K / lam)
    simpa only [Real.norm_eq_abs] using A.mismatch_bound
  have hh := A.thin.const_mul (width lam M K/lam)
  rw [mul_zero] at hh
  have hp := abs_pos.mpr hc
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [A.mismatch_or_small,hh.eventually (gt_mem_nhds (half_pos hp)),
    A.initial.abs.eventually (lt_mem_nhds (half_lt_self hp))] with i hv h₁ h₂
  rw [hv.resolve_right (lt_trans h₁ h₂).not_ge,zero_div,mul_zero]

end Angle

end ThreeBody.Release.Oblique
