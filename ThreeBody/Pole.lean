module

public import ThreeBody.Horizon

/-! # The incoming limit on the shape disk is equilateral -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {T : ℝ}

namespace Motion
variable (H : Motion equal T P) (U : Unaligned P T)
include H U

lemma log_drop {a b k : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b) (hk : 0 < k)
    (hz : ∀ t ∈ Icc a b, k*P.radial t ≤ P.excess t) :
    log (P.zeta b) + k*log b ≤ k*log a := by
  have hs : Icc a b ⊆ Ioo 0 T := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  let f (s : ℝ) := log (P.zeta s) + k*log s
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt f (-2*P.excess t/P.I t + k/t) t := by
    have hp := (hs ht).1
    have hi := H.I_pos (hs ht)
    have hh := (H.shape_bounds U (hs ht)).1
    convert! ((H.zeta_deriv U (hs ht)).log hh.ne').add
      ((Real.hasDerivAt_log hp.ne').const_mul k) using 1
    field_simp
  have hn (t : ℝ) (ht : t ∈ Icc a b) : -2*P.excess t/P.I t + k/t ≤ 0 := by
    have hp := (hs ht).1
    have hi := H.I_pos (hs ht)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (hz t ht) hp.le,
      mul_le_mul_of_nonneg_left (H.inertia_upper U (hs ht)) hk.le]
  have h := integrate_sign hab hd hn
  have he := H.shape_bounds U (hs (left_mem_Icc.mpr hab))
  unfold f at h
  linarith only [h,Real.log_nonpos he.1.le he.2.1]

theorem pole_limit : Tendsto P.zeta (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let A := P.zeta '' Ioo 0 T
  have hn : A.Nonempty := (nonempty_Ioo.mpr H.time).image _
  have hu : 1 ∈ upperBounds A := by
    rintro _ ⟨s,hs,rfl⟩
    exact (H.shape_bounds U hs).2.1
  have hb : BddAbove A := ⟨1,hu⟩
  have hs : sSup A = 1 := by
    apply le_antisymm (csSup_le hn (fun _ h => hu h))
    by_contra! h
    let k := (1-sSup A)/5
    have hk : 0 < k := div_pos (sub_pos.mpr h) (by norm_num)
    have he (t : ℝ) (ht : t ∈ Ioo 0 T) : k*P.radial t ≤ P.excess t := by
      have hl : Tendsto (fun s => k*(P.radial t - P.radial s)) (𝓝[>] (0:ℝ))
          (𝓝 (k*P.radial t)) := by simpa using (H.initial_limit.const_sub (P.radial t)).const_mul k
      apply le_of_tendsto hl
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans ht.2⟩
      have hu' := le_csSup hb (show P.zeta s ∈ A from ⟨s,hs',rfl⟩)
      exact le_trans (mul_le_mul_of_nonneg_right (show k ≤ (1-P.zeta s)/5 from by
        unfold k; linarith only [hu']) (sub_nonneg.mpr (H.radial_mono hs' ht hs.2).le))
        (H.gain_before U hs.1 ht.2 hs.2.le)
    obtain ⟨b,hb0,hbT⟩ := exists_between H.time
    let a := b * exp ((log (P.zeta b)-1)/k)
    have ha : 0 < a := by unfold a; positivity
    have hz := H.shape_bounds U ⟨hb0,hbT⟩
    have hab : a ≤ b := mul_le_of_le_one_right hb0.le (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [log_nonpos hz.1.le hz.2.1]) hk.le))
    have hh := H.log_drop U ha hbT hab hk (fun t ht => he t ⟨ha.trans_le ht.1,ht.2.trans_lt hbT⟩)
    have hh' : k*log a = k*log b + log (P.zeta b) - 1 := by
      rw [show a = _ from rfl,log_mul hb0.ne' (exp_pos _).ne',log_exp]
      field_simp
      ring
    linarith only [hh,hh']
  have hl := (H.area_nonincreasing U).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr H.time) hb
  exact hs ▸ hl

lemma turning {t : ℝ} (ht : t ∈ Ioo 0 T) (hz : P.zeta t < 1) :
    0 < P.excess t := by
  have he : ∀ᶠ u in 𝓝[<] t, P.zeta u < 1 :=
    ((H.zeta_deriv U ht).continuousAt.eventually (gt_mem_nhds hz)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,hs,hst⟩ := (he.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1))).exists
  have hs' : s ∈ Ioo 0 T := ⟨hst.1,hst.2.trans ht.2⟩
  exact lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr hs) (by norm_num))
    (sub_pos.mpr (H.radial_mono hs' ht hst.2))) (H.gain_before U hst.1 ht.2 hst.2.le)

lemma area_strict (hz : ∀ t ∈ Ioo 0 T, P.zeta t < 1) :
    StrictAntiOn P.zeta (Ioo 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun _ ht => (H.zeta_deriv U ht).continuousAt.continuousWithinAt
  intro t h
  have ht := interior_subset h
  rw [(H.zeta_deriv U ht).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (H.shape_bounds U ht).1) (H.turning U ht (hz t ht))) (H.I_pos ht)

end Motion

end ThreeBody
