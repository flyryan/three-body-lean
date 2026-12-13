module

public import ThreeBody.ObliqueAllLeading

/-! # The energy change on any initial segment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma Band.exchange_sample (N : Band P s K Tmax)
    (m : ℝ) (ht : t ∈ Ico 0 P.T) :
    ∃ z ∈ Ioo 0 P.T, exchange P s m t = exchangeRate P m z * t := by
  have hz : exchange P s m 0 = 0 := by simp [exchange,drift,N.zero,N.unit,N.rest]
  rcases ht.1.eq_or_lt with he | hp
  · obtain ⟨x,hx,hx'⟩ := exists_between N.time
    exact ⟨x,⟨hx,hx'⟩,by rw [← he, hz, mul_zero]⟩
  have hc : ContinuousOn (exchange P s m) (Ico 0 P.T) :=
    (N.drift_cont.div_const _).add
      (continuousOn_const.mul (continuousOn_const.sub ((N.ac.mono Ico_subset_Icc_self).pow 2)))
  have hd (z : ℝ) (hh : z ∈ Ioo 0 P.T) :
      HasDerivAt (exchange P s m) (exchangeRate P m z) z := by
    have he := N.small
    convert! ((N.drift_deriv hh).div_const (P.ε^3)).add
      ((((N.da z hh).pow 2).const_sub 1).const_mul m) using 1
    unfold exchangeRate
    field_simp
    ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (exchange P s m) (exchangeRate P m) hp
    (hc.mono (fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩)) (fun _ h => hd _ (Ioo_subset_Ioo_right ht.2.le h))
  rw [hz,sub_zero,sub_zero,eq_div_iff hp.ne'] at he
  exact ⟨x,Ioo_subset_Ioo_right ht.2.le hx,he.symm⟩

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B


lemma f_lim (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => (p i).f (x i)) L (𝓝 (-quad lam r)) := by
  have ht : Tendsto (fun i => (p i).f (x i) - lam * (1 - 3 * (p i).C (x i) ^ 2))
      L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hc _ (half_pos hδ),B.interior] with i N ht
    rw [Real.dist_eq,sub_zero]
    exact (N _ ht).trans_lt (half_lt_self hδ)
  have hh := ht.add ((((B.c_lim.pow 2).const_mul 3).const_sub 1).const_mul lam)
  simpa only [sub_add_cancel,zero_add,quad,← mul_neg,neg_sub] using hh

lemma au_zero (hz : z = 0) :
    Tendsto (fun i => (p i).a (x i) * (p i).u (x i)) L (𝓝 0) := by
  have ht := (B.a_lim.mul_const K).sqrt
  rw [hz,zero_mul,Real.sqrt_zero] at ht
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [B.band,B.interior] with i N hx
  have ha := (N.gap _ (Ioo_subset_Ico_self hx)).le
  apply Real.le_sqrt_of_sq_le
  rw [Function.comp_apply,sq_abs,mul_pow,sq ((p i).a (x i)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (N.speed _ hx) ha

lemma exchange_lim (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => exchangeRate (p i) (quad lam c) (x i)) L (𝓝 0) := by
  have ht : Tendsto (fun i => ((p i).f (x i) + quad lam c) *
      ((p i).a (x i) * (p i).u (x i))) L (𝓝 0) := by
    have hv := (B.f_lim hc).add_const (quad lam c)
    by_cases hz : z = 0
    · simpa only [mul_zero] using hv.mul (B.au_zero hz)
    rw [(B.at_positive hz).1,neg_add_cancel] at hv
    apply hv.zero_mul_isBoundedUnder_le
    refine ⟨K,?_⟩
    change ∀ᶠ i in L, ‖(p i).a (x i) * (p i).u (x i)‖ ≤ K
    filter_upwards [B.band,B.interior] with i N hx
    exact (Real.norm_eq_abs _).trans_le (N.au_bound hx)
  have hv : Tendsto (fun i => (p i).H (x i)) L (𝓝 0) := by
    apply B.remove_scale (b := 0)
    apply B.cubic (D := K^3*Tmax)
    filter_upwards [B.band,B.interior] with i N hx
    exact (N.H_small (Ioo_subset_Ico_self hx)).trans_eq (by ring)
  have hh := hv.zero_mul_isBoundedUnder_le (g := fun i => (p i).g (x i) * (p i).S (x i)) (by
    refine ⟨K,?_⟩
    change ∀ᶠ i in L, ‖(p i).g (x i) * (p i).S (x i)‖ ≤ K
    filter_upwards [B.band,B.interior] with i N hx
    rw [Real.norm_eq_abs]
    exact unit_right (N.torque _ hx) (N.on_circle (Ioo_subset_Ico_self hx)).2)
  have h := (ht.add hh).const_mul 2
  rw [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with i
  unfold exchangeRate
  ring


end Pin
namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

variable {x : ι → ℝ}

lemma exchange_zero (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ)
    (hx : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T) :
    Tendsto (fun i => exchange (p i) s (quad lam c) (x i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, exchange (p i) s (quad lam c) (x i) =
      exchangeRate (p i) (quad lam c) t * x i := by
    filter_upwards [A.band,hx] with i N ht
    exact N.exchange_sample _ ht
  obtain ⟨w,hw,he⟩ := select_points hh
  have hz : Tendsto (fun i => exchangeRate (p i) (quad lam c) (w i)) L (𝓝 0) := by
    apply A.by_pin hw
    exact fun _ _ _ _ _ hl B => B.exchange_lim (fun δ hδ => (hc δ hδ).filter_mono hl)
  have hu := hz.zero_mul_isBoundedUnder_le (g := x) (by
    refine ⟨Tmax,?_⟩
    change ∀ᶠ i in L, ‖x i‖ ≤ Tmax
    filter_upwards [A.band,hx] with i N ht
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.le.trans N.cap)
  exact hu.congr' (he.mono fun _ h => h.symm)


end Angle
namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B

lemma drift_scaled (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) lam δ) :
    Tendsto (fun i => drift (p i) s (x i) / (p i).ε^3) L
      (𝓝 (quad lam c * (z^2-1))) := by
  have hz := (B.exchange_zero hc (B.interior.mono fun _ h => Ioo_subset_Ico_self h)).sub
    (((B.a_lim.pow 2).const_sub 1).const_mul (quad lam c))
  simpa only [exchange, add_sub_cancel_right, zero_sub,← mul_neg,neg_sub] using hz


end Pin

end ThreeBody.Release.Oblique
