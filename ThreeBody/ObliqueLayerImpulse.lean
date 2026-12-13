module

public import ThreeBody.ObliqueBefore

/-! # The fourth-order angular impulse near perpendicular releases -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma Steady.fast (N : Steady P s K Tmax) (ht : Before P t)
    (hy : P.ε^12*(s+K) + P.ε*K^3*Tmax < s/2)
    (hq : P.ε^12 + P.ε^8/(2*s) < 1/4) :
    1/P.ε^2 < P.u t := by
  by_contra! hu
  have hi := Ioo_subset_Ico_self ht.inside
  have ha := N.gap _ hi
  have hs := N.strength
  have he := N.small
  have hb := N.approach hi
  rcases ht.last with h | h
  · have hf := prod_bound ((abs_of_pos (N.sine _ hi)).trans_le h) (N.radial_bound ht.inside)
    have hg := unit_left (N.on_circle hi).1
      (prod_bound (N.H_small hi) ((abs_of_nonneg hb).trans_le hu))
    have hv : Y P s t ≤ P.ε^12*(s+K) + P.ε*K^3*Tmax := by
      unfold Y tangent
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

lemma layer_impulse_value (hs : 0 < s) (lam M v : ℝ) :
    3*lam*v * Power.second.value s + 3*lam*M/2 * Power.third.value s =
      3*lam * √(2/s) * (5*π/32) * (v + 7*M/16) := by
  unfold Power.Kernel.value
  rw [show Power.second.mass = 5*π/32 by rfl,Power.third_mass]
  linear_combination (v + 7*M/16) * Power.torque_value hs lam

namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma fast (hx : ∀ᶠ i in L, Before (p i) (x i)) :
    ∀ᶠ i in L, 1/(p i).ε^2 < (p i).u (x i) := by
  have h₁ := ((A.thin.pow 12).mul_const (s+K)).add ((A.thin.mul_const (K^3)).mul_const Tmax)
  have h₂ := (A.thin.pow 12).add ((A.thin.pow 8).div_const (2*s))
  norm_num at h₁ h₂
  filter_upwards [A.steady,hx,h₁.eventually (gt_mem_nhds (half_pos A.strength)),
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i N H hy hq
  exact N.fast H hy hq

lemma speed_top (hx : ∀ᶠ i in L, Before (p i) (x i)) :
    Tendsto (fun i => (p i).u (x i)) L atTop := by
  have hh : Tendsto (fun i => (p i).ε^2) L (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨A.thin_sq,A.band.mono fun _ N => sq_pos_of_pos N.small⟩
  have ht := tendsto_inv_nhdsGT_zero.comp hh
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [A.fast hx] with i hi
  simpa only [Function.comp_apply,one_div] using hi.le

lemma spin_error (hx : ∀ᶠ i in L, Before (p i) (x i)) :
    Tendsto (fun i => endpointSpin (p i) / (p i).ε^4 - (p i).H (x i) / (p i).ε^4)
      L (𝓝 0) := by
  have hz : Tendsto (fun i => (p i).ε^8) L (𝓝 0) := by simpa using A.thin.pow 8
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hz (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.band,hx] with i N ht
  rw [Function.comp_apply,← sub_div,abs_div,abs_of_pos (pow_pos N.small 4),
    div_le_iff₀ (pow_pos N.small 4)]
  exact ht.spin.trans_eq (by ring)

/-- The effective impulse includes both the small starting tilt and the
mass asymmetry. The definition at a binary is forced by H² ≤ K a. -/
theorem impulse_limit :
    Tendsto (fun i => endpointSpin (p i) / (p i).ε^4) L
      (𝓝 (3*lam * √(2/s) * (5*π/32) * (v + 7*M/16))) := by
  obtain ⟨x,hx⟩ := A.select_before
  have hf := A.speed_top hx
  have h₂ := ((Power.second.clock_limit A.strength).comp hf).const_mul (3*lam*v)
  have h₃ := ((Power.third.clock_limit A.strength).comp hf).const_mul (3*lam*M/2)
  have hz := (A.spin_error hx).add
    ((A.discrepancy_zero (hx.mono fun _ h => h.inside)).add (h₂.add h₃))
  rw [zero_add,zero_add,layer_impulse_value A.strength] at hz
  apply hz.congr'
  filter_upwards with i
  simp only [Function.comp_apply,discrepancy,sub_add_cancel]

end Layer

end ThreeBody.Release.Oblique
