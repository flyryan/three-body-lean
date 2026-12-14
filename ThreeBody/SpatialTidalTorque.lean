module

public import ThreeBody.SpaceFlyoutForever
public import ThreeBody.SpatialBurrauConicRates

/-! # Full spatial torque of the tidal force on an inner pair -/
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

/-- Relative angular momentum as a vector. -/
def spin (P Z : Triple3) := moment (pair P) (pair Z)

lemma spin_perp (x y : E) :
    2*|⟪y,x⟫| * ‖moment x y‖ ≤ ‖x‖^2 * ‖y‖^2 := by
  have hb := sq_nonneg (|⟪y,x⟫|-‖moment x y‖)
  rw [sub_sq,sq_abs,real_inner_comm x y] at hb
  rw [real_inner_comm x y]
  linarith only [hb,moment_norm x y]

open Newton.Transport

lemma torque_point (hd : 0 < d) (hy : d ≤ ‖y‖) (x : E) :
    ‖moment x (variation y x)‖ ≤ (3/2)*‖x‖^2/d^3 := by
  have hpos := hd.trans_le hy
  have h : moment x (variation y x) = -(3*⟪y,x⟫/‖y‖^5) • moment x y := by
    ext i
    fin_cases i <;> simp [variation,moment] <;> ring
  rw [h,norm_smul,Real.norm_eq_abs,abs_neg,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (by positivity : 0 < ‖y‖^5)]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hd.le hy 3))
  field_simp
  linarith only [spin_perp x y]

lemma cross_rate {p : ℝ → E} (h : HasDerivAt p W s) (x : E) :
    HasDerivAt (fun t => moment x (p t)) (moment x W) s := by
  apply vector_rate
  have hc (i j : Fin 3) := ((coord_deriv h j).const_mul (x i)).sub
    ((coord_deriv h i).const_mul (x j))
  intro i
  fin_cases i
  · exact hc 1 2
  · exact hc 2 0
  exact hc 0 1

theorem torque_line (hd : 0 < d) (h : ∀ s ∈ Icc (0:ℝ) 1, d ≤ ‖y+s • x‖) :
    ‖moment x (pull (y+x)) - moment x (pull y)‖ ≤ (3/2)*‖x‖^2/d^3 := by
  let q := fun s : ℝ => moment x (pull (y+s • x))
  let K := (3/2)*‖x‖^2/d^3
  have he := displacement (m:=q) (g₀:=fun a => -K*a) zero_le_one (by
    intro s hs
    have hj : HasDerivAt (fun s : ℝ => y+s • x) x s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const x).const_add y
    refine ⟨_,_,cross_rate (deriv_pull hj (hd.trans_le (h s hs))) x,
      (hasDerivAt_id' s).const_mul (-K),?_⟩
    rw [mul_one,neg_neg]
    exact torque_point hd (h s hs) x)
  simpa only [q,one_smul,zero_smul,add_zero,mul_zero,mul_one,zero_sub,neg_neg] using he

end Tidal

end ThreeBody.Space
