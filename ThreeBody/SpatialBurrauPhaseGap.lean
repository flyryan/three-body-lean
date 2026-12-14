module

public import ThreeBody.SpatialBurrauTracking

/-! # A bounded angle when a prescribed direction is absent -/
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

/-- A bounded angular coordinate on the complement of the positive real ray.
It changes by half the physical angle in the opposite direction. -/
def phaseGap (x y : ℝ) := arctan (y / (√(x^2+y^2) - x))

lemma branch_positive (h : 0 < a^2+b^2) (hn : ¬ (b = 0 ∧ 0 < a)) :
    0 < √(a^2+b^2) - a := by
  have hp := Real.sqrt_pos.mpr h
  have hs := Real.sq_sqrt h.le
  by_contra! hx
  have ha : 0 < a := by linarith
  have hb : b = 0 := by nlinarith [sq_nonneg b]
  exact hn ⟨hb,ha⟩

lemma branch_algebra (hr : 0 < r) (he : r^2 = a^2+b^2) (hd : 0 < r-a) (c d : ℝ) :
    1/(1+(b/(r-a))^2) * ((d*(r-a)-b*((2*a*c+2*b*d)/(2*r)-c))/(r-a)^2) =
      (b*c-a*d)/(2*(a^2+b^2)) := by
  rw [←he]
  have hx : 1+(b/(r-a))^2 = 2*r/(r-a) := by
    field_simp
    linarith only [he]
  rw [hx]
  field_simp
  linear_combination d*he

lemma phase_rate {X Y : ℝ → ℝ} (hx : HasDerivAt X c t) (hy : HasDerivAt Y d t)
    (hr : 0 < X t ^ 2 + Y t ^ 2) (hn : ¬ (Y t = 0 ∧ 0 < X t)) :
    HasDerivAt (fun v => phaseGap (X v) (Y v))
      ((Y t*c-X t*d)/(2*(X t^2+Y t^2))) t := by
  have hd := branch_positive hr hn
  have hz : HasDerivAt (fun x => X x^2+Y x^2) (2*X t*c+2*Y t*d) t := by
    convert! (hx.pow 2).add (hy.pow 2) using 1
    norm_num
  rw [←branch_algebra (Real.sqrt_pos.mpr hr) (Real.sq_sqrt hr.le) hd c d]
  exact (hy.div ((hz.sqrt hr.ne').sub hx) hd.ne').arctan

end Burrau

end ThreeBody.Space
