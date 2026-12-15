module

public import ThreeBody.SpatialKeplerPotential

/-! # The derivative of the tidal correction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Newton.Transport
variable {F G : ℝ → E}

lemma symmetric (x y z : E) : ⟪variation x y,z⟫ = ⟪variation x z,y⟫ := by
  rw [variation,variation,inner_sub_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm y z]
  ring

lemma potential_deriv (hf : HasDerivAt F x t) (hp : 0 < ‖F t‖) :
    HasDerivAt (fun t => ‖F t‖⁻¹) (-⟪pull (F t),x⟫) t := by
  convert ((length_deriv hf hp).inv hp.ne') using 1
  rw [pull,real_inner_smul_left]
  field_simp

lemma defect_rate (hf : HasDerivAt F x t) (hg : HasDerivAt G y t)
    (hp : 0 < ‖F t‖) (hq : 0 < ‖F t+G t‖) :
    HasDerivAt (fun s => defect (F s) (G s))
      (-⟪x,residual (F t) (G t)⟫-⟪y,pull (F t+G t)-pull (F t)⟫) t := by
  convert! ((potential_deriv (hf.add hg) hq).sub (potential_deriv hf hp)).add
    ((deriv_pull hf hp).inner ℝ hg) using 1
  change -⟪x,residual (F t) (G t)⟫-⟪y,pull (F t+G t)-pull (F t)⟫ =
    -⟪pull (F t+G t),x+y⟫ - -⟪pull (F t),x⟫ +
      (⟪pull (F t),y⟫+⟪variation (F t) x,G t⟫)
  rw [symmetric,real_inner_comm _ x,real_inner_comm _ y,residual]
  simp only [inner_sub_left,inner_add_right]
  ring

end Tidal.Scattering

end ThreeBody.Space
