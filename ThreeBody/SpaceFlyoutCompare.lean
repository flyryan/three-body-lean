module

public import ThreeBody.SpaceFlyoutAlternative

/-! # Checking both work allowances on the same orbit -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

open ThreeBody.Space.Burrau

lemma alternative_check (hp : ‖Q-realize finalBox.q‖ ≤ (1/10000:ℚ))
    (hv : ‖V-realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    alternative.Check Q V := by
  have h := q_bounds hp
  have k := v_bounds hv
  obtain ⟨a,b⟩ := h.outer_size
  have hd := alternative_gap h
  have hs : 284/58 ≤ Flyout.speed system Q V := by
    rw [Flyout.speed, Early.outward,le_div_iff₀ (by linarith : 0 < ‖Flyout.offset system Q‖)]
    linarith only [b,dot_bound h k]
  obtain ⟨hw,ht⟩ := alternative_losses hd
  have hk : 7/4 ≤ ‖Tidal.spin Q V‖ := by
    refine le_trans (spin_bound h k) ?_
    have hx := PiLp.norm_apply_le (Tidal.spin Q V) 2
    simpa [Tidal.spin,moment,det,Real.norm_eq_abs] using hx
  refine ⟨by linarith only [hd],by linarith only [hs],?_,?_,?_⟩
  · have hu : 2*(system.G*system.total)/alternative.gap Q ≤ 396/43 := by
      rw [div_le_iff₀ (by linarith : 0 < alternative.gap Q),
        show 2*(system.G*system.total)=396 by norm_num [system,Masses.total]]
      linarith only [hd]
    rw [Tidal.Bounds.surplus,show alternative.v = 23/6 by rfl]
    linarith only [hu,pow_le_pow_left₀ (by norm_num) hs 2]
  · rw [show Tidal.gm system/alternative.L = 162/14 by norm_num [Tidal.gm,system,alternative]]
    linarith only [hw,alternative_energy h hv]
  rw [show alternative.j = 1 by rfl]
  linarith only [ht,hk]

/-- The strength of the alternative check can be compared directly with
the unmodified work allowance of the Oklo terminal criterion. In the notation
of that criterion, s = ρ₀ - 14 and δ = ρ₀'²/2 - 198/s. -/
theorem original_allowance (hp : ‖Q-realize finalBox.q‖ ≤ (1/10000:ℚ))
    (hv : ‖V-realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    let s := ‖Flyout.offset system Q‖ - 14
    let δ := (Flyout.speed system Q V)^2/2 - 198/s
    0 < s ∧ 0 < Flyout.speed system Q V ∧ 0 < δ ∧
    Tidal.specific system Q V + 36*√(2*162*14)/(√(2*δ)*s^2) < -(162/14) := by
  intro s δ
  have h := q_bounds hp
  have k := alternative_check hp hv
  have hs : 43 ≤ s := by unfold s; linarith only [h.outer_size.1]
  have hu : (23/6:ℝ)^2 ≤ 2*δ := by
    have hb := k.speed_bound
    rw [Tidal.Bounds.surplus,show alternative.v = 23/6 by rfl,
      show 2*(system.G*system.total)=396 by norm_num [system,Masses.total],
      show alternative.gap Q = s by change ‖Flyout.offset system Q‖ - 1*14 = s; rw [one_mul]] at hb
    unfold δ
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hb]
  have ht : 0 < δ := by linarith only [hu]
  have hb := Real.le_sqrt_of_sq_le hu
  have hm : (23/6:ℝ)*43^2 ≤ √(2*δ)*s^2 :=
    mul_le_mul hb (pow_le_pow_left₀ (by norm_num) hs 2) (by norm_num) (by positivity)
  have hw : √(2*162*14:ℝ) ≤ 68 := Real.sqrt_le_iff.mpr (by norm_num)
  have hc : 36*√(2*162*14)/(√(2*δ)*s^2) ≤ 2/5 := by
    rw [div_le_iff₀ (by linarith only [hm] : 0 < √(2*δ)*s^2)]
    calc
      _ ≤ 36 * (68:ℝ) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ ≤ (2/5:ℝ) * ((23/6:ℝ)*43^2) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)
  exact ⟨by linarith only [hs],k.forward,ht,by linarith only [hc,alternative_energy h hv]⟩

theorem Route.alternative_future (hc : Route firstBox finalBox) (hp : Perturbed Q V)
    (H : MaximalFlight system Q V D F) : alternative.Future F D 67 := by
  obtain ⟨ht,hq,hv⟩ := hc.arrive hp H
  exact (alternative_check hq hv).future (ht 67 (by norm_num)).1 H

end Newton.Pythagoras

end ThreeBody.Space
