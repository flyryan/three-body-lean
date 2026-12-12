module

public import ThreeBody.Ejection

/-! # Conservation and vanishing of angular momentum at total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)

lemma cont_right {T : ℝ} (h : 0 < T) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  exact (hc 0 (left_mem_Icc.mpr h.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT h) Ioo_subset_Icc_self))

lemma cont_left {T : ℝ} (h : 0 < T) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) :
    Tendsto f (𝓝[<] T) (𝓝 (f T)) := by
  exact (hc T (right_mem_Icc.mpr h.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT h) Ioo_subset_Icc_self))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def spin (P : Path E) (u z : E) (t : ℝ) :=
  ⟪P.x t,u⟫*⟪P.v t,z⟫ + ⟪P.y t,u⟫*⟪P.w t,z⟫ -
  ⟪P.v t,u⟫*⟪P.x t,z⟫ - ⟪P.w t,u⟫*⟪P.y t,z⟫

lemma inner_fixed {t : ℝ} {x : ℝ → E} {v : E} (hx : HasDerivAt x v t) (u : E) :
    HasDerivAt (fun s => ⟪x s,u⟫) ⟪v,u⟫ t := by
  simpa only [inner_zero_right,zero_add] using hx.inner ℝ (hasDerivAt_const t u)

lemma short_product {r J : ℝ} (hr : 0 < r) (hj : 0 ≤ J) (x y u z : E)
    (hx : ‖x‖^2 ≤ 2*r*J) (hy : r*‖y‖^2 ≤ 2*J) :
    |⟪x,u⟫*⟪y,z⟫| ≤ 2*J*‖u‖*‖z‖ := by
  have hp : ‖x‖*‖y‖ ≤ 2*J := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul hx hy (by positivity) (by positivity)]
  rw [abs_mul]
  apply le_trans (mul_le_mul (abs_real_inner_le_norm x u) (abs_real_inner_le_norm y z)
    (abs_nonneg _) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ‖u‖*‖z‖)]

namespace Motion
variable {D : Euler ι} {T : ℝ} {P : Path E} (H : Motion D T P)
include H

lemma spin_deriv (u z : E) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (spin P u z) 0 t := by
  have hx := H.dx t ht
  have hy := H.dy t ht
  have hv := H.dv t ht
  have hw := H.dw t ht
  convert! ((((inner_fixed hx u).mul (inner_fixed hv z)).add
      ((inner_fixed hy u).mul (inner_fixed hw z))).sub
      ((inner_fixed hv u).mul (inner_fixed hx z))).sub
      ((inner_fixed hw u).mul (inner_fixed hy z)) using 1
  simp only [Form.X,Form.Y,inner_neg_left,inner_add_left,real_inner_smul_left]
  ring

lemma no_spin [Nonempty ι] {J : ℝ → ℝ} (V : Virial T P J) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (u z : E) : spin P u z s = 0 := by
  have hlim : Tendsto (fun r => 8*J r*‖u‖*‖z‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [V.initial,mul_zero,zero_mul] using
      (((cont_right H.time V.cont).const_mul 8).mul_const ‖u‖).mul_const ‖z‖
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT H.time] with r hr
  obtain ⟨t,ht,hv⟩ := H.speed_sample V le_rfl hr.2.le hr.1
  have htT : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans hr.2⟩
  rw [const_open (H.spin_deriv u z) hs htT]
  have ht0 := H.radial_pos htT
  rw [← V.interior t htT] at ht0
  have hl := H.J_mono V (Ioo_subset_Icc_self htT) (Ioo_subset_Icc_self hr) ht.2
  have hJ := ht0.trans hl
  have hi := (H.early V htT).trans (show 2*t*J t ≤ 2*r*J r from
    mul_le_mul (by linarith [ht.2]) hl.le ht0.le (by linarith [hr.1]))
  unfold Path.I at hi
  simp only [Path.energy2,sub_zero,V.initial] at hv
  have hxx : ‖P.x t‖^2 ≤ 2*r*J r := (le_add_of_nonneg_right (sq_nonneg _)).trans hi
  have hyy : ‖P.y t‖^2 ≤ 2*r*J r := (le_add_of_nonneg_left (sq_nonneg _)).trans hi
  have hvv : r*‖P.v t‖^2 ≤ 2*J r := by
    nlinarith only [hv,mul_nonneg hr.1.le (sq_nonneg ‖P.w t‖)]
  have hww : r*‖P.w t‖^2 ≤ 2*J r := by
    nlinarith only [hv,mul_nonneg hr.1.le (sq_nonneg ‖P.v t‖)]
  have h1 := short_product hr.1 hJ.le _ _ u z hxx hvv
  have h2 := short_product hr.1 hJ.le _ _ u z hyy hww
  have h3 := short_product hr.1 hJ.le _ _ z u hxx hvv
  have h4 := short_product hr.1 hJ.le _ _ z u hyy hww
  unfold spin
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).2,(abs_le.mp h4).2]
  · linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h4).1]

end Motion
end ThreeBody
