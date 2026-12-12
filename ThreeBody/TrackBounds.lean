module

public import ThreeBody.CurveLimit

/-! # A common time and space bound for zero energy, independent of the softening -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}

namespace Dynamics
variable {t : ℝ} (H : Dynamics D δ k P t)
include H

lemma inertia : HasDerivAt P.I (2 * P.radial t) t := by
  convert! H.dx.norm_sq.add H.dy.norm_sq using 1
  unfold Path.radial
  ring

def rate (D : Euler ι) (δ k : ℝ) (P : Path E) (t : ℝ) :=
  P.energy2 t - (D.matrix δ k (P.x t) (P.y t)).Q (P.x t) (P.y t)

lemma radial : HasDerivAt P.radial (rate D δ k P t) t := by
  convert! (H.dx.inner ℝ H.dv).add (H.dy.inner ℝ H.dw) using 1
  simp only [rate,Path.energy2,Form.eval_inner,real_inner_self_eq_norm_sq,inner_neg_right]
  ring

lemma rate_positive (hδ : 0 ≤ δ) (hk : 0 < k)
    (he : P.energy2 t = 2*(k*D.soft δ (P.x t) (P.y t))) :
    k*D.soft δ (P.x t) (P.y t) ≤ rate D δ k P t := by
  have h : (D.matrix δ k (P.x t) (P.y t)).Q (P.x t) (P.y t) ≤
      k*D.soft δ (P.x t) (P.y t) := by
    rw [Euler.matrix_eq,Euler.soft,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hd := H.safe i
    have hr := Real.sqrt_pos.mpr hd
    have hc := D.pos i
    unfold Euler.weight
    field_simp
    rw [Real.sq_sqrt hd.le,Euler.distSq]
    exact le_add_of_nonneg_left hδ
  unfold rate
  linarith only [he,h]

end Dynamics
namespace Variational

omit [InnerProductSpace ℝ E] in
lemma modulus_close {x : ℝ → E} {M : ℝ} (hc : ContinuousOn x unit)
    (hh : ∀ a ∈ inside, ∀ b ∈ inside, a < b → ‖x b - x a‖^2 ≤ M*(b-a)) :
    Modulus M x := by
  have h (a : ℝ) (ha : a ∈ inside) (b : ℝ) (hb : b ∈ unit) (hab : a < b) :
      ‖x b - x a‖^2 ≤ M*(b-a) := by
    rcases hb.2.eq_or_lt with e|e
    · subst b
      have ht : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto_of_tendsto (((end_tendsto zero_lt_one hc).sub_const (x a)).norm.pow 2)
        ((ht.sub_const a).const_mul M)
      filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht
      exact hh a ha t ⟨ha.1.trans ht.1,ht.2⟩ ht.1
    exact hh a ha b ⟨ha.1.trans hab,e⟩ hab
  intro a ha b hb hab
  rcases hab.eq_or_lt with e|e
  · subst b; simp
  rcases ha.1.eq_or_lt with he|he
  · subst a
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (x 0)) :=
      (hc 0 left).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
    apply le_of_tendsto_of_tendsto ((hx.const_sub (x b)).norm.pow 2)
      ((ht.const_sub b).const_mul M)
    filter_upwards [Ioo_mem_nhdsGT e] with t ht
    exact h t ⟨ht.1,ht.2.trans_le hb.2⟩ b hb ht.2
  exact h a ⟨he,e.trans_le hb.2⟩ b hb e

namespace Track
variable (H : Track δ T P)
include H

lemma fan : Fan equal δ (T^2) 1 P := ⟨sq_pos_of_pos H.time,H.flow,H.free,H.still⟩

lemma radial_mono (hδ : 0 ≤ δ) : MonotoneOn P.radial inside := by
  apply mono_open (fun t ht => (H.flow t ht).radial)
  intro t ht
  apply le_trans _ ((H.flow t ht).rate_positive hδ H.fan.scale (H.zero _ ht))
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),mul_zero,← H.zero t ht]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma radial_positive (hδ : 0 ≤ δ) {t : ℝ} (ht : t ∈ inside) : 0 ≤ P.radial t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope P.I (fun x => 2*P.radial x) ht.1
    (((H.xc.norm.pow 2).add (H.yc.norm.pow 2)).mono (Icc_subset_Icc_right ht.2.le))
    (fun _ h => (H.flow _ ⟨h.1,h.2.trans ht.2⟩).inertia)
  rw [show P.I 0 = 0 by simp [Path.I,H.x0,H.y0],sub_zero,sub_zero] at he
  apply le_trans _ (H.radial_mono hδ ⟨hc.1,hc.2.trans ht.2⟩ ht hc.2.le)
  have hh : 0 ≤ P.I t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [he,div_nonneg hh ht.1.le]

lemma size_mono (hδ : 0 ≤ δ) : MonotoneOn P.I unit :=
  mono_closed ((H.xc.norm.pow 2).add (H.yc.norm.pow 2)) (fun t ht => (H.flow t ht).inertia)
    (fun _ ht => mul_nonneg (by norm_num) (H.radial_positive hδ ht))

lemma cap (hδ : 0 ≤ δ) {t : ℝ} (ht : t ∈ inside) : P.radial t ≤ 2*P.I 1 := by
  let u := max t (1/2)
  have hu : u ∈ inside := ⟨ht.1.trans_le (le_max_left _ _),max_lt ht.2 (by norm_num)⟩
  have hp := H.radial_positive hδ hu
  apply (H.radial_mono hδ ht hu (le_max_left _ _)).trans
  have hh := (le_div_iff₀ hu.1).mp (H.fan.upper hu (P.x u) (P.y u))
  rw [Form.eval_inner,← (H.fan.rep hu).1,← (H.fan.rep hu).2] at hh
  change P.radial u * u ≤ P.I u at hh
  have hi := H.size_mono hδ (Ioo_subset_Icc_self hu) right hu.2.le
  linarith only [hi,hh,mul_le_mul_of_nonneg_left (show 1/2 ≤ u from le_max_right _ _) hp]

lemma control {M : ℝ} (hδ : 0 ≤ δ) (hM : 4*P.I 1 ≤ M) : BoundedArc M P := by
  have h (a : ℝ) (ha : a ∈ inside) (b : ℝ) (hb : b ∈ inside) (hab : a < b) :
      ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤ M*(b-a) := by
    have hh (s : ℝ) (hs : s ∈ inside) :
        P.energy2 s ≤ 2*Dynamics.rate equal δ (T^2) P s :=
      (H.zero _ hs).trans_le (mul_le_mul_of_nonneg_left
        ((H.flow s hs).rate_positive hδ H.fan.scale (H.zero _ hs)) (by norm_num))
    apply (chord_upper ha hb hab (fun t ht => (H.flow t ht).dx)
      (fun t ht => (H.flow t ht).dy) (fun t ht => (H.flow t ht).radial) hh).trans
    rw [mul_comm M,show 2*(b-a)*(P.radial b-P.radial a) =
      (b-a)*(2*(P.radial b-P.radial a)) by ring]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [H.cap hδ hb,H.radial_positive hδ ha,hM]) (sub_nonneg.mpr hab.le)
  exact ⟨H.x0,H.y0,H.xc,H.yc,modulus_close H.xc fun a ha b hb hab =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (h a ha b hb hab),
    modulus_close H.yc fun a ha b hb hab =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h a ha b hb hab)⟩

end Track
end Variational

end ThreeBody
