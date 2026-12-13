module

public import ThreeBody.PowerEndpoint
public import ThreeBody.PowerTorqueExpansion

/-! # The first two corrections to the sixth-power law -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

lemma factor_identity (b e : ℝ) :
    factor b e ^ 2 = 1 + (7/2-b)*e +
      (133/16-7*b/2 + 2*W₁ b*W₂ b*e + W₂ b^2*e^2)*e^2 := by
  unfold factor W₁ W₂
  ring

lemma factor_scale {s : ℝ} (hs : 0 < s) (lam b e : ℝ) :
    2*s*((W₀ s lam * factor b e) / s)^2 = (15*π*lam/(16*s))^2 * factor b e ^ 2 := by
  rw [← gap_value hs]
  unfold W₀
  ring

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}
variable {s lam Tmax b : ℝ} (A : Family L p s lam Tmax d)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ)
    (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Expansion (p i) lam b δ)
include A hc hg

lemma squared_factor :
    Matches L (fun i => (p i).ε) (fun i => (p i).a (p i).T / (p i).ε^6)
      (fun i => (15*π*lam/(16*s))^2 * factor b (p i).ε^2) := by
  have hw := (factor_limit b A.thin).const_mul (W₀ s lam)
  have h₀ := (A.W_match hc hg).div_const_target (A.impulse_match hc)
    A.impulse hw A.strength
  have hu := A.W_limit.div A.impulse A.strength.ne'
  have hv := hw.div_const s
  have h₁ := h₀.square hu hv
  have h₂ := (A.energy_match hc).mul h₁ (hu.pow 2) tendsto_const_nhds
  refine Matches.trans (Matches.of_eq ?_)
    (h₂.trans (Matches.of_eq (Eventually.of_forall fun _ => factor_scale A.strength lam b _)))
  filter_upwards [A.impulse.eventually (lt_mem_nhds A.strength)] with i hi
  have hn : (p i).ε^3 * ((p i).u (p i).T * (p i).W (p i).T) ≠ 0 := ne_of_gt hi
  simp only [ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0),not_or] at hn
  obtain ⟨he,hu,hw⟩ := hn
  field_simp

/-- The quadratic coefficient still depends on the position of the inner
center of mass, before division by the final outer span. -/
theorem gap_second :
    Tendsto (fun i => ((p i).a (p i).T / (p i).ε^6 -
      (15*π*lam/(16*s))^2 * (1 + (7/2-b)*(p i).ε)) / (p i).ε^2) L
      (𝓝 ((15*π*lam/(16*s))^2 * (133/16 - 7*b/2))) := by
  have h₁ := A.squared_factor hc hg
  unfold Matches at h₁
  have h₂ := (((A.thin.const_mul (2*W₁ b*W₂ b)).const_add (133/16-7*b/2)).add
    ((A.thin.pow 2).const_mul (W₂ b^2))).const_mul ((15*π*lam/(16*s))^2)
  have h := h₁.add h₂
  rw [zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [A.pos] with i hi
  rw [factor_identity]
  field_simp
  ring

theorem gap_first :
    Tendsto (fun i => ((p i).a (p i).T / (p i).ε^6 -
      (15*π*lam/(16*s))^2) / (p i).ε) L
      (𝓝 ((15*π*lam/(16*s))^2 * (7/2-b))) := by
  have h := ((A.gap_second hc hg).mul A.thin).add_const
    ((15*π*lam/(16*s))^2 * (7/2-b))
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [A.pos] with i hi
  field_simp
  ring

end Family
end ThreeBody.Release.Power
