module

public import ThreeBody.SpatialBurrauConic

/-! # How the orbit of the pair changes under the outer tide -/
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

variable {u v : ℝ → E}

lemma vector_rate (h : ∀ i : Fin 3, HasDerivAt (fun a => u a i) (x i) t) :
    HasDerivAt u x t := by
  have g : HasDerivAt (fun a i => u a i) (fun i => x i) t := hasDerivAt_pi.mpr h
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t g

lemma radial_rate (hx : 0 < ‖u t‖) (hu : HasDerivAt u y t) :
    HasDerivAt (fun s => ‖u s‖) (⟪u t,y⟫/‖u t‖) t := by
  have h := hu.norm_sq.sqrt (sq_pos_of_pos hx).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  field_simp

lemma moment_rate (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t) :
    HasDerivAt (fun a => moment (u a) (v a)) (moment (u t) W) t := by
  have dm (i j : Fin 3) :
      HasDerivAt (fun a => u a i*v a j - u a j*v a i)
        (u t i*W j - u t j*W i) t := by
    convert! ((coord_deriv hu i).mul (coord_deriv hv j)).sub
      ((coord_deriv hu j).mul (coord_deriv hv i)) using 1
    simp only [pull,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  apply vector_rate
  intro i
  fin_cases i
  · exact dm 1 2
  · exact dm 2 0
  exact dm 0 1

/-- Only the tide from the escaping mass changes the eccentricity vector. -/
def drift (x y W : E) :=
  (2*⟪y,W⟫/9) • x - (⟪x,W⟫/9) • y - (⟪x,y⟫/9) • W

lemma ecc_rate (hx : 0 < ‖u t‖) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t) :
    HasDerivAt (fun a => ecc (u a) (v a)) (drift (u t) (v t) W) t := by
  have h := ((hv.norm_sq.div_const 9).sub
    ((hasDerivAt_const t (1:ℝ)).div (radial_rate hx hu) hx.ne')).smul hu
  have k := ((hu.inner ℝ hv).div_const 9).smul hv
  convert! h.sub k using 1
  ext i
  simp only [drift,pull,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    Pi.sub_apply,Pi.div_apply,real_inner_comm (v t) (u t),PiLp.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

end Burrau

end ThreeBody.Space
