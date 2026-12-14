module

public import ThreeBody.SpatialBurrauPerturb

/-! # Energy of nearby three-dimensional launches -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

lemma Nearby.slow (h : Nearby r Q V) : masses.spread V ≤ 1 := by
  obtain ⟨hx,hy,hz⟩ := component_bounds h.size h.velocity
  have a := extended_side hy hx
  have b := extended_side hz hy
  have c := extended_side hz hx
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,norm_zero,zero_add] at a b c
  have ha := pow_le_pow_left₀ (norm_nonneg _) a 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) b 2
  have hc := pow_le_pow_left₀ (norm_nonneg _) c 2
  simp only [Masses.spread,Masses.relative,masses,Masses.total,real_inner_self_eq_norm_sq]
  linarith only [ha,hb,hc]

lemma Nearby.binding (h : Nearby r Q V) : 25/2 ≤ masses.binding Q := by
  obtain ⟨hx,hy,hz⟩ := component_bounds h.size h.position
  obtain ⟨pa,pb,pc⟩ := h.position.clear h.size
  obtain ⟨h₁,h₂,h₃⟩ := Horizon.initial_sides
  have a := extended_side hy hx
  have b := extended_side hz hy
  have c := extended_side hz hx
  rw [h₁] at a
  rw [h₂] at b
  rw [h₃] at c
  change (25:ℝ)/2 ≤ (1*3*4/‖Q.2.1-Q.1‖ + 1*4*5/‖Q.2.2-Q.2.1‖ + 1*3*5/‖Q.2.2-Q.1‖)
  have ha := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*3*4) (by linarith) a
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*4*5) (by linarith) b
  have hc := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1*3*5) (by linarith) c
  linarith only [ha,hb,hc]

theorem Nearby.energy (h : Nearby r Q V) : masses.energyOf Q V ≤ -12 := by
  rw [Masses.energyOf]
  linarith only [h.slow,h.binding]

end Burrau

end ThreeBody.Space
