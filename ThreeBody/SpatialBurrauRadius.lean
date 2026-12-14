module

public import ThreeBody.SpatialBurrauData

/-! # An angular component keeps the bound pair apart -/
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

lemma abs_det (B C : E) : |det B C| ≤ 2*‖B‖*‖C‖ := by
  have h (v : E) (i : Fin 3) : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
  unfold det
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) (norm_nonneg _))

lemma det_square (B C : E) : (det B C)^2 ≤ ‖B‖^2*‖C‖^2 := by
  have h (v : E) : v 0^2+v 1^2 ≤ ‖v‖^2 := by
    rw [norm3]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ (B 0^2 + B 1^2)*(C 0^2 + C 1^2) := by
      unfold det
      linarith only [sq_nonneg (B 0*C 0+B 1*C 1)]
    _ ≤ _ := mul_le_mul (h B) (h C) (by positivity) (sq_nonneg _)

lemma relative_energy (V : Triple3) :
    masses.spread V = 20/9*‖pair V‖^2 + 9/4*‖away V‖^2 := by
  simp only [Masses.spread,Masses.relative,Masses.total,real_inner_self_eq_norm_sq,
    Seven.masses,pair,away,norm3,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma kinetic (V : Triple3) : 20/9*‖pair V‖^2 ≤ masses.spread V := by
  rw [relative_energy]
  exact le_add_of_nonneg_right (by positivity)

lemma energy_bound (h : ‖pair P‖ ≤ 2) (hd : 30 ≤ ‖away P‖)
    (he : masses.energyOf P Z ≤ -12) : 10/9*‖pair Z‖^2+11 ≤ 20/‖pair P‖ := by
  obtain ⟨a,b⟩ := third P h
  have ha : 12/‖P.2.1-P.1‖ ≤ (12:ℝ)/28 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hb : 15/‖P.2.2-P.1‖ ≤ (15:ℝ)/28 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  rw [Masses.energyOf,Masses.binding] at he
  have hz := kinetic Z
  change masses.spread Z / 2 - (1*3*4/‖P.2.1-P.1‖ + 1*4*5/‖pair P‖ +
    1*3*5/‖P.2.2-P.1‖) ≤ -12 at he
  linarith only [he,hz,ha,hb]

theorem radius (h : ‖pair P‖ ≤ 2) (hd : 30 ≤ ‖away P‖)
    (he : masses.energyOf P Z ≤ -12) (hj : 1/6 ≤ |turn P Z|) :
    1/648 < ‖pair P‖ ∧ ‖pair P‖ < 2 := by
  have hq := energy_bound h hd he
  have hp : 0 < ‖pair P‖ := by
    by_contra! hn
    rw [le_antisymm hn (norm_nonneg _),div_zero] at hq
    linarith only [hq,sq_nonneg ‖pair Z‖]
  rw [le_div_iff₀ hp] at hq
  have hw := (pow_le_pow_left₀ (by norm_num) hj 2).trans
    (show |turn P Z|^2 ≤ ‖pair P‖^2*‖pair Z‖^2 by
      rw [sq_abs]; exact det_square _ _)
  have hr : ‖pair Z‖^2*‖pair P‖ < 18 := by linarith
  constructor
  · linarith only [hw,mul_lt_mul_of_pos_right hr hp]
  linarith only [hq,mul_nonneg (sq_nonneg ‖pair Z‖) hp.le]

lemma Departing.corridor (h : Departing P Z) (he : masses.energyOf P Z ≤ -12) :
    Corridor P 0 :=
  ⟨(radius h.close.le (by linarith [h.far]) he (by linarith [h.rotation])).1.le,
    h.close.le,by linarith [h.far]⟩

end Burrau

end ThreeBody.Space
