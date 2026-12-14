module

public import ThreeBody.SpatialTidalSpeed

/-! # Exact derivatives of binding energy, angular momentum and remaining allowances -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

set_option maxHeartbeats 550000 in
lemma energy_rate (h : b.Zone (f t)) (hf : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (M.accel (f t)) t) :
    HasDerivAt (fun u => specific M (f u) (deriv f u))
      ⟪pair (deriv f t),field M (f t)⟫ t := by
  have hp := b.lower.trans_le h.big
  have hr := radial_rate (u:=fun t => pair (f t)) hp (pair_deriv hf)
  have hv := pair_deriv ha
  rw [relative] at hv
  convert! (hv.norm_sq.div_const 2).sub ((hasDerivAt_const t (gm M)).div hr hp.ne') using 1
  rw [inner_sub_right,pull,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (pair (f t)) (pair (deriv f t))]
  field_simp
  ring

lemma spin_rate (hf : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (M.accel (f t)) t) :
    HasDerivAt (fun u => spin (f u) (deriv f u))
      (moment (pair (f t)) (field M (f t))) t := by
  have hd := pair_deriv hf
  have hv := pair_deriv ha
  rw [relative] at hv
  have dm (i j : Fin 3) :
      HasDerivAt (fun a => pair (f a) i * pair (deriv f a) j -
        pair (f a) j * pair (deriv f a) i)
        (pair (f t) i * field M (f t) j - pair (f t) j * field M (f t) i) t := by
    convert! ((coord_deriv hd i).mul (coord_deriv hv j)).sub
      ((coord_deriv hd j).mul (coord_deriv hv i)) using 1
    simp only [pull,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  apply vector_rate
  intro i
  fin_cases i
  · exact dm 1 2
  · exact dm 2 0
  exact dm 0 1

lemma tail_rate (h : b.Zone (f t)) (hf : HasDerivAt f (deriv f t) t)
    (hs : b.v ≤ Flyout.speed M (f t) (deriv f t)) (ha : 0 ≤ a) :
    ∃ w, HasDerivAt (fun u => b.tail a (f u)) w t ∧ a/b.gap (f t)^3 ≤ -w := by
  have hv := b.pace
  have hp := h.outer
  refine ⟨-(a*Flyout.speed M (f t) (deriv f t)/(b.v*b.gap (f t)^3)),?_,?_⟩
  · convert! (hasDerivAt_const t a).div
      (((b.gap_rate h hf).pow 2).const_mul (2*b.v)) (by dsimp; positivity) using 1
    norm_num
    field_simp
  rw [neg_neg]
  field_simp
  exact mul_le_mul_of_nonneg_left hs ha

end Bounds

end Tidal

end ThreeBody.Space
