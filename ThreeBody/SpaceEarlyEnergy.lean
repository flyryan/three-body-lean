module

public import ThreeBody.SpaceEarlyArrival

/-! # Energy margin for a full spatial initial error box. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
lemma joint_side {x₀ y₀ : E} (hx : ‖x-x₀‖ ≤ 1/1000) (hy : ‖y-y₀‖ ≤ 1/1000) :
    ‖x-y‖ ≤ ‖x₀-y₀‖ + 1/500 := by
  have h := norm_sub_le_norm_sub_add_norm_sub x x₀ y
  have h' := norm_sub_le_norm_sub_add_norm_sub x₀ y₀ y
  rw [norm_sub_rev y₀ y] at h'
  linarith only [h,h',hx,hy]

lemma near_spread (h : Nearby r Q V) : masses.spread V ≤ 1/100 := by
  obtain ⟨hx,hy,hz⟩ := component_bounds h.size h.velocity
  have a := joint_side hy hx
  have b := joint_side hz hy
  have c := joint_side hz hx
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,norm_zero,zero_add] at a b c
  have ha := pow_le_pow_left₀ (norm_nonneg _) a 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) b 2
  have hc := pow_le_pow_left₀ (norm_nonneg _) c 2
  simp only [Masses.spread,Masses.relative,masses,Masses.total,real_inner_self_eq_norm_sq]
  linarith only [ha,hb,hc]

lemma near_binding (h : Nearby r Q V) : 2561/200 ≤ masses.binding Q := by
  obtain ⟨hx,hy,hz⟩ := component_bounds h.size h.position
  obtain ⟨pa,pb,pc⟩ := h.position.clear h.size
  obtain ⟨h₁,h₂,h₃⟩ := Horizon.initial_sides
  have a := joint_side hy hx
  have b := joint_side hz hy
  have c := joint_side hz hx
  rw [h₁] at a
  rw [h₂] at b
  rw [h₃] at c
  change (2561:ℝ)/200 ≤ (1*3*4/‖Q.2.1-Q.1‖ + 1*4*5/‖Q.2.2-Q.2.1‖ + 1*3*5/‖Q.2.2-Q.1‖)
  have ha := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*3*4) (by linarith) a
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*4*5) (by linarith) b
  have hc := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*3*5) (by linarith) c
  linarith only [ha,hb,hc]

theorem near_energy (h : Nearby r Q V) : masses.energyOf Q V ≤ -64/5 := by
  rw [Masses.energyOf]
  linarith only [near_spread h,near_binding h]

end Early

end Burrau

end ThreeBody.Space
