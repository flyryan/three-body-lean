module

public import ThreeBody.SpatialSeparation

/-! # Sufficient strict inequalities for every allowed rounding at a pair of endpoints -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

/-- Conditions on the grid spacing h and the state error d. -/
structure Margins (M : Masses) (e T ε b h d : ℝ) : Prop where
  pos : 0 < b
  tol : 0 < ε
  mesh : 0 < h
  err : 0 ≤ d
  small : h < 1/12
  fits : d + 36*h < requiredRadius b ε
  slack : 2*(1+|T|)*d < b/2 * clockGap M e b h

lemma radius_mono (hb : 0 < b) (hh : b ≤ a) (hε : 0 < ε) :
    requiredRadius b ε ≤ requiredRadius a ε := by
  unfold requiredRadius
  gcongr

lemma close_height {v : ℝ → Sphere} {a₀ : ℕ → Sphere} (D : DiskData v a₀)
    (H : Margins M e T ε b h d) (hb : b ≤ (v u).2.2) (hu : |u| ≤ 1/2)
    (hk : |k| ≤ 1/2) (hd : |u-k| ≤ 3*h) : b/2 ≤ (v k).2.2 := by
  have h₁ := ((sphere_height_sub _ _).trans (D.variation hu hk (by norm_num)))
  norm_num at h₁
  have h₂ := H.fits.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  linarith only [hb,H.err,H.pos,h₂,hd,(abs_le.mp h₁).2]

lemma signs (H : Margins M e T ε b h d)
    {X Y : Sphere} (hX : b/2 ≤ X.2.2) (hY : b/2 ≤ Y.2.2)
    (h₁ : clockGap M e b h ≤ T - stamp X) (h₂ : clockGap M e b h ≤ stamp Y - T)
    (hA : ‖X-A‖ ≤ d) (hB : ‖Y-B‖ ≤ d) :
    timeResidual T A + (1+|T|)*d < 0 ∧ (1+|T|)*d < timeResidual T B := by
  have hp := div_pos H.pos two_pos
  have hg := gap_pos M e H.pos H.mesh
  have hx := mul_le_mul hX h₁ hg.le (hp.le.trans hX)
  have hy := mul_le_mul hY h₂ hg.le (hp.le.trans hY)
  have h₃ := residual_eq T (hp.trans_le hX)
  have h₄ := residual_eq T (hp.trans_le hY)
  constructor
  · linarith only [hx,h₃,H.slack,(abs_le.mp (residual_bound T hA)).1]
  linarith only [hy,h₄,H.slack,(abs_le.mp (residual_bound T hB)).2]

end Horizon

end ThreeBody.Space
