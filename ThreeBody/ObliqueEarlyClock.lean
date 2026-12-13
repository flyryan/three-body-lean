module

public import ThreeBody.ObliqueAll

/-! # A time comparison on an arbitrary interior prefix -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Band
variable (N : Band P s K Tmax)
include N

lemma virial_cont : ContinuousOn (virial P s) (Ico 0 P.T) :=
  (continuousOn_const.mul (continuousOn_id' _)).sub
    ((N.ac.mono Ico_subset_Icc_self).mul N.uc)

lemma virial_bound (ht : t ∈ Ioo 0 P.T) : |virial P s t| ≤ 2*s*Tmax+K := by
  apply (abs_sub _ _).trans (add_le_add _ (N.au_bound ht))
  have := N.strength
  have := ht.1
  rw [abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (ht.2.le.trans N.cap) (by positivity)

lemma virial_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (virial P s) (weight P s t / P.a t) t := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  convert! ((hasDerivAt_id' t).const_mul (2*s)).sub
    ((N.da t ht).mul (N.du t ht)) using 1
  unfold weight drift
  field_simp
  ring


lemma compare {y dy : ℝ → ℝ} (ht : t ∈ Ioo 0 P.T) (hc : ContinuousOn y (Ico 0 P.T))
    (hd : ∀ z ∈ Ioo 0 P.T, HasDerivAt y (dy z) z) (hz : y 0 = 0) :
    ∃ z ∈ Ioo 0 P.T,
      y t * weight P s z = P.a z * dy z * virial P s t := by
  have hi : Icc 0 t ⊆ Ico 0 P.T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have ho : Ioo 0 t ⊆ Ioo 0 P.T := Ioo_subset_Ioo_right ht.2.le
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (virial P s) (fun z => weight P s z / P.a z) ht.1 (N.virial_cont.mono hi)
    (fun _ h => N.virial_deriv (ho h)) y dy (hc.mono hi) (fun z h => hd z (ho h))
  rw [hz,show virial P s 0 = 0 by simp [virial,N.rest],sub_zero,sub_zero,
    ← mul_div_assoc,div_eq_iff (N.gap _ (Ioo_subset_Ico_self (ho hx))).ne'] at he
  exact ⟨x,ho hx,by linarith only [he]⟩

end Band

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

variable {x : ι → ℝ}

lemma weight_lim (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => weight (p i) s (x i)) L (𝓝 s) := by
  have h : Tendsto (fun i => weight (p i) s (x i) - s) L (𝓝 0) := by
    apply A.remove_scale (b := 0)
    apply A.cubic (D := K * (4*K^2*Tmax) + K^4)
    filter_upwards [A.band,hx] with i N ht
    have ha := N.a_bound ht
    have h₁ := prod_bound ha (N.drift_small (Ioo_subset_Ico_self ht))
    have h₂ := prod_bound (prod_bound (abs_of_pos (pow_pos N.small 3)).le (N.force _ ht))
      (prod_bound (prod_bound ha ha) ha)
    have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
    rw [show (p i).a (x i) * (p i).a (x i) * (p i).a (x i) = (p i).a (x i)^3 by ring] at hh
    unfold weight
    rw [sub_right_comm,add_sub_cancel_left]
    exact hh.trans_eq (by ring)
  simpa only [sub_add_cancel,zero_add] using h.add_const s

lemma weighted_test {y dy : ι → ℝ → ℝ}
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (hc : ∀ᶠ i in L, ContinuousOn (y i) (Ico 0 (p i).T) ∧
      (∀ t ∈ Ioo 0 (p i).T, HasDerivAt (y i) (dy i t) t) ∧ y i 0 = 0)
    (hd : ∀ w : ι → ℝ, (∀ᶠ i in L, w i ∈ Ioo 0 (p i).T) →
      Tendsto (fun i => (p i).a (w i) * dy i (w i)) L (𝓝 0)) :
    Tendsto (fun i => y i (x i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, y i (x i) * weight (p i) s t =
      (p i).a t * dy i t * virial (p i) s (x i) := by
    filter_upwards [A.band,hc,hx] with i N H ht
    exact N.compare ht H.1 H.2.1 H.2.2
  obtain ⟨w,hw,he⟩ := select_points hh
  have hz := (hd _ hw).zero_mul_isBoundedUnder_le (g := fun i => virial (p i) s (x i))
    (by
      refine ⟨2*s*Tmax+K,?_⟩
      change ∀ᶠ i in L, ‖virial (p i) s (x i)‖ ≤ 2*s*Tmax+K
      filter_upwards [A.band,hx] with i N ht
      exact (Real.norm_eq_abs _).trans_le (N.virial_bound ht))
  have hu := A.weight_lim hw
  have hv := hz.div hu A.strength.ne'
  rw [zero_div] at hv
  apply hv.congr'
  filter_upwards [he,hu.eventually (lt_mem_nhds A.strength)] with i hi hp
  rw [Pi.div_apply,← hi,mul_div_cancel_right₀ _ (ne_of_gt hp)]


end Window

end ThreeBody.Release.Oblique
