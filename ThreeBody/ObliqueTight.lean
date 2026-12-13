module

public import ThreeBody.ObliqueProfile

/-! # Weighted angular freezing in the perpendicular layer -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma Band.spin_point (N : Band P s K Tmax) (ht : t ∈ Ioo 0 P.T) :
    ∃ x ∈ Ioo 0 P.T, P.H t/P.ε^3 = drive P x * t := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope P.H
    (fun x => P.ε^3 * P.g x * P.a x^2 * P.S x) ht.1
    (N.Hc.mono fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩)
    (fun _ h => N.dH _ (Ioo_subset_Ioo_right ht.2.le h))
  rw [N.zero,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
  refine ⟨x,Ioo_subset_Ioo_right ht.2.le hx,?_⟩
  rw [← he]
  have := N.small
  unfold drive
  field_simp

lemma Stable.angle_point (N : Stable P s K Tmax) (ht : t ∈ Ioo 0 P.T) :
    ∃ x ∈ Ioo 0 P.T, ∃ k : ℝ, |k| ≤ (1+K)*Tmax ∧
      P.a t ^ 2 * (P.C t - P.C 0) / P.ε^3 = P.H x / P.ε^3 * k := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope P.C
    (fun x => P.H x * P.S x * (1 / P.a x^2 + P.j x)) ht.1
    (N.Cc.mono fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩)
    (fun _ h => N.dC _ (Ioo_subset_Ioo_right ht.2.le h))
  rw [sub_zero,eq_div_iff ht.1.ne'] at he
  have hi := Ioo_subset_Ioo_right ht.2.le hx
  have hc := Ioo_subset_Ico_self hi
  have ha := N.gap _ hc
  have hb := N.gap _ (Ioo_subset_Ico_self ht)
  have hj := N.recoil _ hi
  refine ⟨x,hi,P.S x * (P.a t^2*(1/P.a x^2 + P.j x)) * t,?_,?_⟩
  · apply prod_bound _ ((abs_of_pos ht.1).trans_le (ht.2.le.trans N.cap))
    apply unit_left (N.on_circle hc).2
    rw [mul_add,← mul_div_assoc,mul_one]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_of_nonneg (by positivity : 0 ≤ P.a t^2 / P.a x^2),
        div_le_one (sq_pos_of_pos ha)]
      exact pow_le_pow_left₀ hb.le
        (N.a_falls (Ioo_subset_Icc_self hi) (Ioo_subset_Icc_self ht) hx.2.le) _
    exact unit_left ((abs_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_one₀ hb.le (N.gap_le_one (Ioo_subset_Ico_self ht))))
      ((abs_of_nonneg hj.1).trans_le hj.2)
  rw [← he]
  ring

namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma drive_small (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => drive (p i) (x i)) L (𝓝 0) := by
  apply A.by_locus hx
  intro _ _ _ _ B
  have hh := B.rescaled_drive.mul B.thin
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [B.band] with i N
  exact div_mul_cancel₀ _ N.small.ne'

lemma spin_small (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).H (x i)/(p i).ε^3) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T,
      (p i).H (x i)/(p i).ε^3 = drive (p i) t * x i := by
    filter_upwards [A.band,hx] with i N ht
    exact N.spin_point ht
  obtain ⟨w,hw,he⟩ := select_points hh
  have hu := (A.drive_small hw).zero_mul_isBoundedUnder_le (g := x) (by
    refine ⟨Tmax,?_⟩
    change ∀ᶠ i in L, ‖x i‖ ≤ Tmax
    filter_upwards [A.band,hx] with i N ht
    rw [Real.norm_eq_abs,abs_of_pos ht.1]
    exact ht.2.le.trans N.cap)
  exact hu.congr' (he.mono fun _ h => h.symm)

end Layer

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A


lemma angle_tight (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v))
    {x : ι → ℝ} (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => (p i).a (x i)^2 * ((p i).C (x i) - (p i).C 0) / (p i).ε^3)
      L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, ∃ k : ℝ, |k| ≤ (1+K)*Tmax ∧
      (p i).a (x i)^2 * ((p i).C (x i) - (p i).C 0) / (p i).ε^3 =
        (p i).H t / (p i).ε^3 * k := by
    filter_upwards [A.stable,hx] with i N ht
    exact N.angle_point ht
  obtain ⟨w,hw,he⟩ := select_points hh
  have hh' := (A.layer le_rfl hv).spin_small hw
  have hlim := hh'.abs.mul_const ((1+K)*Tmax)
  rw [abs_zero,zero_mul] at hlim
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [he] with i hi
  obtain ⟨k,hk,h⟩ := hi
  rw [Function.comp_apply,h,abs_mul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

end Window

end ThreeBody.Release.Oblique
