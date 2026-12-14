module

public import ThreeBody.SpatialBurrauMark

/-! # The chosen sign distinguishes a bearing from its antipode -/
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

variable {A L : E}

namespace Anomaly
variable {u v : ℝ → E} {N : E}

lemma Bound.transverse (h : Bound x y) (hk : 0 < horiz L L)
    (ha : a₀ (axis L) x y = c₀ (axis L) x y) : det L x = 0 := by
  rw [a₀,c₀,h.translate,inner_sub_right,real_inner_smul_right,axis_proj L x] at ha
  have he : (scale x y^2/9)*(det L x/√(horiz L L)) = 0 := by linarith only [ha]
  have hp := h.scale_pos
  have hl := Real.sqrt_pos.mpr hk
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (by positivity))).resolve_right hl.ne'

lemma Bound.oriented (h : Bound x y) (hk : 0 < horiz L L)
    (hj : j = 1 ∨ j = -1) (hs : 1/6 ≤ j*det x y)
    (ha : a₀ (axis L) x y = c₀ (axis L) x y)
    (hb : b₀ (axis L) x y =
      root j (a₀ (axis L) x y) (b₀ (axis L) x y) (c₀ (axis L) x y)) :
    det L x = 0 ∧ 0 < horiz L x := by
  have ht := h.transverse hk ha
  have hb' : 0 < j*b₀ (axis L) x y := by
    rw [hb,root,←mul_assoc,show j*j = 1 by rcases hj with rfl|rfl <;> norm_num,one_mul]
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (h.safety hk))
  have hl := Real.sqrt_pos.mpr hk
  have hp := h.scale_pos
  have hr := h.pos
  rw [b₀,sinPart,real_inner_smul_right,axis_proj,mul_left_comm,←mul_div_assoc] at hb'
  have hg : 0 < j*det L y :=
    by simpa only [zero_mul] using (lt_div_iff₀ hl).mp (pos_of_mul_pos_right hb' (by positivity))
  have he := horizontal_cross L x y
  rw [ht] at he
  have he' : horiz L x*(j*det L y) = (j*det x y)*horiz L L := by
    linear_combination -j*he
  refine ⟨ht,pos_of_mul_pos_left ?_ hg.le⟩
  rw [he']
  exact mul_pos (lt_of_lt_of_le (by norm_num) hs) hk

end Anomaly

end Burrau

end ThreeBody.Space
