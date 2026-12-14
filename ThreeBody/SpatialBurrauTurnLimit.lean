module

public import ThreeBody.SpatialBurrauVelocity

/-! # A nonzero limiting spin for the bound pair -/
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

lemma inverse_square_tail (ha : T ≤ a) :
    HasDerivAt (fun u => 24/(28+(u-T))^2) (-(48/(28+(a-T))^3)) a := by
  have hd : 0 < 28+(a-T) := by linarith
  have hg : HasDerivAt (fun u => 28+(u-T)) 1 a :=
    ((hasDerivAt_id' a).sub_const T).const_add _
  convert! (hasDerivAt_const a (24:ℝ)).div (hg.pow 2) (pow_ne_zero 2 hd.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The transverse component is enough to rule out an asymptotically
radial binary. The error decays quadratically. -/
theorem Launch.spin_limit (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    ∃ J : ℝ, 1/5 ≤ |J| ∧ Tendsto (fun t => turn (f t) (deriv f t)) atTop (𝓝 J) ∧
      ∀ t ≥ T, |J - turn (f t) (deriv f t)| ≤ 24/(28+(t-T))^2 := by
  have ht := (horizon_clock T).atTop_pow₀ (by norm_num : (2:ℕ) ≠ 0)
  obtain ⟨J,hu,hb⟩ := remaining (T:=T) (m:=fun t => turn (f t) (deriv f t))
    (ht.const_div_atTop 24) (by
      intro a ha
      have z := h.continue (h.forever H ha) ha
      have h₀ := sub_nonneg.mpr ha
      have hx := right_mem_Icc.mpr ha
      refine ⟨by positivity,_,_,turn_deriv (z.velocity a hx) (z.force a hx),
        inverse_square_tail ha,?_⟩
      rw [neg_neg,Real.norm_eq_abs,spin_rate]
      apply (abs_det _ _).trans
      have hh := z.region a hx
      exact (mul_le_mul (show 2*‖pair (f a)‖ ≤ 4 by linarith [hh.upper]) (hh.tidal h₀)
        (norm_nonneg _) (by norm_num)).trans (by rw [←mul_div_assoc]; norm_num))
  simp only [Real.norm_eq_abs] at hb
  refine ⟨J,?_,hu,hb⟩
  have hh := hb T le_rfl
  have hz := abs_sub_abs_le_abs_sub (turn (f T) (deriv f T)) J
  rw [sub_self,add_zero,abs_sub_comm] at hh
  linarith only [h.departure.rotation,hh,hz]

end Burrau

end ThreeBody.Space
