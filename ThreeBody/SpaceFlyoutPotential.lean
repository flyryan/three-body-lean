module

public import ThreeBody.SpaceFlyoutInput

/-! # Uniform negative energy on the full input box -/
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

lemma Perturbed.slow (h : Perturbed Q V) : system.spread V ≤ 1 := by
  obtain ⟨hx,hy,hz⟩ := component_bounds noise_bound h.velocity
  have a := extended_side hy hx
  have b := extended_side hz hy
  have c := extended_side hz hx
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,norm_zero,zero_add] at a b c
  have ha := pow_le_pow_left₀ (norm_nonneg _) a 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) b 2
  have hc := pow_le_pow_left₀ (norm_nonneg _) c 2
  simp only [Masses.spread,Masses.relative,system,Masses.total,real_inner_self_eq_norm_sq]
  linarith only [ha,hb,hc]

lemma Perturbed.binding (h : Perturbed Q V) : 251 ≤ system.binding Q := by
  obtain ⟨hx,hy,hz⟩ := component_bounds noise_bound h.position
  obtain ⟨pa,pb,pc⟩ := h.apart
  obtain ⟨h₁,h₂,h₃⟩ := side_lengths
  have a := extended_side hy hx
  have b := extended_side hz hy
  have c := extended_side hz hx
  rw [h₁] at a
  rw [h₂] at b
  rw [h₃] at c
  change (251:ℝ) ≤ (1*36*77/‖Q.2.1-Q.1‖ + 1*77*85/‖Q.2.2-Q.2.1‖ + 1*36*85/‖Q.2.2-Q.1‖)
  have ha := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*36*77) (by linarith) a
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*77*85) (by linarith) b
  have hc := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*36*85) (by linarith) c
  linarith only [ha,hb,hc]

theorem Perturbed.energy (h : Perturbed Q V) : system.energyOf Q V ≤ -250 := by
  rw [Masses.energyOf]
  linarith only [h.slow,h.binding]

end Newton.Pythagoras

end ThreeBody.Space
