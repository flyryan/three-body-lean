module

public import ThreeBody.ObliqueStable

/-! # An interior approximation to both ordinary and singular terminal states -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def lastH (P : Track) := endpointSpin P / P.S 0

structure Probe (P : Track) (t : ℝ) : Prop where
  inside : t ∈ Ioo 0 P.T
  time : |t - P.T| ≤ P.ε^12
  spin : |lastH P - reducedH P t| ≤ P.ε^12
  last : sineRatio P t ≤ P.ε^12 ∨ P.a t ≤ P.ε^12

lemma Sector.probe (N : Sector P s K Tmax) : ∃ t ∈ Ioo 0 P.T, Probe P t := by
  have hp := pow_pos N.small 12
  have hm : ∀ᶠ t in 𝓝[<] P.T, sineRatio P t ≤ P.ε^12 ∨ P.a t ≤ P.ε^12 := by
    by_cases hd : 0 < P.a P.T
    · have hh := (end_tendsto N.time (N.finish hd).2.2.2.1).div_const (P.S 0)
      rw [(N.finish hd).2.2.2.2,zero_div] at hh
      exact (hh.eventually (gt_mem_nhds hp)).mono fun _ h => Or.inl (le_of_lt h)
    exact ((end_tendsto N.time N.ac).eventually (gt_mem_nhds
      ((le_of_not_gt hd).trans_lt hp))).mono fun _ h => Or.inr (le_of_lt h)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] P.T) (𝓝 P.T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[<] P.T, t ∈ Ioo 0 P.T := Ioo_mem_nhdsLT N.time
  have he : Tendsto (reducedH P) (𝓝[<] P.T) (𝓝 (lastH P)) := N.spin_end.div_const _
  obtain ⟨z,hz,hu,hs,hw⟩ := (hi.and ((Metric.tendsto_nhds.mp ht _ hp).and
    ((Metric.tendsto_nhds.mp he _ hp).and hm))).exists
  rw [Real.dist_eq] at hu
  rw [Real.dist_eq,abs_sub_comm] at hs
  exact ⟨z,hz,hz,hu.le,hs.le,hw⟩

lemma Stable.fast (N : Stable P s K Tmax) (ht : Probe P t)
    (hy : P.ε^12*(s+K) + P.ε*spinCap K Tmax < s/2)
    (hq : P.ε^12 + P.ε^8/(2*s) < 1/4) :
    1/P.ε^2 < P.u t := by
  by_contra! hu
  have hi := Ioo_subset_Ico_self ht.inside
  have ha := N.gap _ hi
  have hs := N.strength
  have he := N.small
  have hb := N.approach hi
  rcases ht.last with h | h
  · have hf := prod_bound ((abs_of_pos ((N.ratio hi).1)).trans_le h) (N.radial_bound ht.inside)
    have hg := unit_left (N.on_circle hi).1
      (prod_bound (N.reducedH_small hi) ((abs_of_nonneg hb).trans_le hu))
    have hv : reducedY P s t ≤ P.ε^12*(s+K) + P.ε*spinCap K Tmax := by
      rw [normal_Y]
      apply add_le_add ((le_abs_self _).trans hf)
      apply (le_abs_self _).trans (hg.trans_eq _)
      field_simp
    exact hy.not_ge ((N.largeY _ hi).trans hv)
  have hv : Q P s t ≤ P.ε^12 + P.ε^8/(2*s) := by
    calc
      Q P s t ≤ P.ε^12 * (1 + (1/P.ε^2)^2 / (2*s)) := by
        unfold Q
        gcongr
      _ = _ := by field_simp
  exact hq.not_ge ((N.Q_floor ht.inside).trans hv)


namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

variable {x : ι → ℝ}

lemma select_probe : ∃ x : ι → ℝ, ∀ᶠ i in L, Probe (p i) (x i) := by
  obtain ⟨x,_,he⟩ := select_points (A.sector.mono fun _ N => N.probe)
  exact ⟨x,he⟩

lemma fast (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    ∀ᶠ i in L, 1/(p i).ε^2 < (p i).u (x i) := by
  have h₁ := ((A.thin.pow 12).mul_const (s+K)).add (A.thin.mul_const (spinCap K Tmax))
  have h₂ := (A.thin.pow 12).add ((A.thin.pow 8).div_const (2*s))
  norm_num at h₁ h₂
  filter_upwards [A.stable,hx,h₁.eventually (gt_mem_nhds (half_pos A.strength)),
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i N H hy hq
  exact N.fast H hy hq

lemma speed_top (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => (p i).u (x i)) L atTop := by
  have hh : Tendsto (fun i => (p i).ε^2) L (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa using A.thin.pow 2 : Tendsto (fun i => (p i).ε^2) L (𝓝 0)),A.band.mono fun _ N => sq_pos_of_pos N.small⟩
  have ht := tendsto_inv_nhdsGT_zero.comp hh
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [A.fast hx] with i hi
  simpa only [Function.comp_apply,one_div] using hi.le


lemma spin_error (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => (lastH (p i) / (p i).ε^3 -
      reducedH (p i) (x i) / (p i).ε^3) / (p i).ε) L (𝓝 0) := by
  have hz : Tendsto (fun i => (p i).ε^8) L (𝓝 0) := by simpa using A.thin.pow 8
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hz (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.band,hx] with i N ht
  rw [Function.comp_apply,← sub_div,div_div,← pow_succ,abs_div,abs_of_pos (pow_pos N.small 4),
    div_le_iff₀ (pow_pos N.small 4)]
  exact ht.spin.trans_eq (by ring)

end Window

end ThreeBody.Release.Oblique
