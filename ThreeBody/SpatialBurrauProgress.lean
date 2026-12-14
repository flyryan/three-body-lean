module

public import ThreeBody.SpatialBurrauSpin

/-! # Outward speed in a single fixed direction -/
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

lemma forward_unit (h : Departing P Z) :
    ∃ U : E, ‖U‖ = 1 ∧ 32 ≤ ⟪U,away P⟫ ∧ 2 ≤ ⟪U,away Z⟫ := by
  have hd : 0 < ‖away P‖ := by linarith [h.far]
  refine ⟨(‖away P‖⁻¹ : ℝ) • away P,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hd.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,←mul_assoc,
      inv_mul_cancel₀ hd.ne',one_mul]
    exact h.far
  rw [real_inner_smul_left,le_inv_mul_iff₀ hd,mul_comm]
  exact h.speed

lemma projected (hU : ‖U‖ = 1) (x : E) : |⟪U,x⟫| ≤ ‖x‖ := by
  simpa only [hU,one_mul] using abs_real_inner_le_norm U x

namespace Stretch

lemma push (h : Stretch f T t) (hU : ‖U‖ = 1) (hv : 2 ≤ ⟪U,away (deriv f T)⟫) :
    3/2 ≤ ⟪U,away (deriv f t)⟫ := by
  have H := lower (p₀ := fun s => ⟪U,away (deriv f s)⟫) h.time
    (by norm_num : (0:ℝ) ≤ 12) (fun s hs => ⟨_,scalar_deriv U (h.force s hs),
      (abs_le.mp ((projected hU _).trans
        ((h.region s hs).outer_force (sub_nonneg.mpr hs.1)))).1⟩)
  linarith only [H,hv]

theorem progress (h : Stretch f T t) : 32+3/2*(t-T) ≤ ‖away (f t)‖ := by
  obtain ⟨U,hu,hq,hv⟩ := forward_unit h.initial
  have H := travel (p₀ := fun s => ⟪U,away (f s)⟫) h.time
    (fun s hs => ⟨_,scalar_deriv U (h.velocity s hs),(h.restrict hs).push hu hv⟩)
  exact (add_le_add_left hq _).trans (H.trans (le_trans (le_abs_self _) (projected hu _)))

end Stretch

end Burrau

end ThreeBody.Space
