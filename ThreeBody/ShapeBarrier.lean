module

public import ThreeBody.ShapePressure

/-! # A differential comparison between shape change and contraction -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Round

/-- A function starting above zero cannot dip below zero if its
derivative is nonnegative wherever its value is negative. Only a
one-sided bound near the open endpoint is needed. -/
lemma open_barrier {f g h : ℝ → ℝ} {T : ℝ}
    (lo : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hl : ∀ t ∈ Ioo 0 T, h t ≤ f t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo 0 T, f t < 0 → 0 ≤ g t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 ≤ f t := by
  by_contra! hn
  obtain ⟨a,ha,hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.1)).and
    (lo.eventually (lt_mem_nhds (show f t/2 < 0 by linarith only [hn])))).exists
  have sub : Icc a t ⊆ Ioo 0 T := fun _ h =>
    ⟨ha.1.trans_le h.1,h.2.trans_lt ht.2⟩
  have hc : ContinuousOn f (Icc a t) := fun _ h => (hd _ (sub h)).continuousAt.continuousWithinAt
  have hak := left_mem_Icc.mpr ha.2.le
  have h₁ := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc (f t/2)
  obtain ⟨b,⟨hb,hf⟩,hb'⟩ := h₁.exists_isMaxOn (f := id)
    ⟨a,hak,(show f t/2 ≤ f a from (lt_of_lt_of_le hh (hl a (sub hak))).le)⟩ continuousOn_id
  change f t/2 ≤ f b at hf
  have hbt : b < t := hb.2.lt_of_ne fun he => by rw [he] at hf; linarith only [hn,hf]
  have h₀ (u : ℝ) (hu : u ∈ Ioo b t) : u ∈ Ioo 0 T :=
    ⟨(sub hb).1.trans hu.1,hu.2.trans ht.2⟩
  obtain ⟨u,hu,hv⟩ := exists_hasDerivAt_eq_slope f g hbt
    (hc.mono (Icc_subset_Icc_left hb.1)) (fun u h => hd u (h₀ u h))
  have hu' : f u < f t/2 := by
    by_contra! hp
    have hh : u ≤ b := hb' ⟨⟨hb.1.trans hu.1.le,hu.2.le⟩,hp⟩
    exact hu.1.not_ge hh
  have hk := hg _ (h₀ u hu) (by linarith only [hn,hu'])
  rw [eq_div_iff (sub_pos.mpr hbt).ne'] at hv
  linarith only [hv,mul_nonneg hk (sub_pos.mpr hbt).le,hn,hf]

def coeff (m L : ℝ) := m/(4*L)

lemma barrier_rate {m L W w I D d z A U : ℝ}
    (hm : 0 < m) (hL : 1 ≤ L) (hi : 0 < I) (hz : 0 ≤ z) (hu : 0 < U)
    (ha : 0 ≤ W) (hb : m*I*A ≤ 2*W) (hc : m/2*z*U ≤ w)
    (hd : d ≤ L*U) (hs : D^2 ≤ 2*L*I*U)
    (hn : W - coeff m L * z * D < 0) :
    0 ≤ w - coeff m L * (A*D + z*d) := by
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < coeff m L := by unfold coeff; positivity
  have h₁ : 0 < D := pos_of_mul_pos_right
    (show 0 < coeff m L*z*D by linarith only [hn,ha]) (mul_nonneg hp.le hz)
  have h₂ : A*D ≤ z*U := by
    apply le_of_mul_le_mul_left _ (mul_pos hm hi)
    have h₃ := mul_le_mul_of_nonneg_right hb h₁.le
    have h₄ := mul_lt_mul_of_pos_right (sub_neg.mp hn) h₁
    have h₅ := mul_le_mul_of_nonneg_left hs (mul_nonneg hp.le hz)
    have h₆ : coeff m L * 4 * L = m := by unfold coeff; field_simp
    linarith only [h₃,h₄,h₅,congrArg (fun x => x*z*I*U) h₆]
  have h₃ := mul_le_mul_of_nonneg_left hd hz
  rw [sub_nonneg,coeff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hm.le,
    mul_le_mul_of_nonneg_left h₃ hm.le,mul_le_mul_of_nonneg_right hc hl.le,
    mul_le_mul_of_nonneg_right hL (show 0 ≤ m*z*U by positivity)]

end ThreeBody.Round
