module

public import ThreeBody.SpatialBurrauRobust
public import ThreeBody.SpaceNewtonTransportRemainder

/-! # Sharp outer potential and force envelopes for a short bound pair. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}

/-- The gap to the barycenter of the 4,5 pair is r. Projecting the inner
edge onto this ray gives signed displacement z. At z = -6/5 the lighter
body is closest to the escaper. -/
def mean (r z : ℝ) := (4/9)/(r+5/9*z) + (5/9)/(r-4/9*z)
def meanSq (r z : ℝ) := (4/9)/(r+5/9*z)^2 + (5/9)/(r-4/9*z)^2
def potential (r : ℝ) := mean r (-6/5)
def force (r : ℝ) := meanSq r (-6/5)
def den (r z : ℝ) := (r+5/9*z)*(r-4/9*z)

lemma weights (hr : 47/10 ≤ r) (hz : |z| ≤ 6/5) :
    0 < r+5/9*z ∧ 0 < r-4/9*z := by
  rw [abs_le] at hz
  constructor <;> linarith

lemma den_positive (hr : 47/10 ≤ r) (hz : |z| ≤ 6/5) : 0 < den r z := by
  exact mul_pos (weights hr hz).1 (weights hr hz).2

lemma den_min (hr : 47/10 ≤ r) (hz : |z| ≤ 6/5) :
    den r (-6/5) ≤ den r z := by
  have ha := (abs_le.mp hz).1
  have hb : z^2 ≤ (6/5:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  unfold den
  nlinarith only [hb,mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr ha)]

lemma mean_identity (hr : 47/10 ≤ r) (hz : |z| ≤ 6/5) :
    r * mean r z = 1 + 20/81 * (z^2 / den r z) := by
  obtain ⟨ha,hb⟩ := weights hr hz
  unfold mean den
  generalize hv : r+5/9*z = v₁ at ha ⊢
  generalize hw : r-4/9*z = v₂ at hb ⊢
  field_simp
  subst v₁ v₂
  ring

lemma spread_identity (hr : 47/10 ≤ r) (hz : |z| ≤ 6/5) :
    meanSq r z = (mean r z)^2 + 20/81 * (z / den r z)^2 := by
  obtain ⟨ha,hb⟩ := weights hr hz
  unfold mean meanSq den
  generalize hv : r+5/9*z = v₁ at ha ⊢
  generalize hw : r-4/9*z = v₂ at hb ⊢
  field_simp
  subst v₁ v₂
  ring

lemma extremes (hr : 47/10 ≤ r) (hz : |z| ≤ 6/5) :
    mean r z ≤ potential r ∧ meanSq r z ≤ force r := by
  have h₀ : |(-6/5:ℝ)| ≤ 6/5 := by norm_num
  have hd := den_positive hr h₀
  have hm := den_min hr hz
  have hp : 0 ≤ mean r z := by
    obtain ⟨ha,hb⟩ := weights hr hz
    unfold mean
    positivity
  have hq : mean r z ≤ potential r := by
    apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
    rw [potential,mean_identity hr hz,mean_identity hr h₀]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div₀ (by positivity) _ hd hm
    rw [←sq_abs z,←sq_abs (-6/5:ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num; exact hz) _
  refine ⟨hq,?_⟩
  rw [force,spread_identity hr hz,spread_identity hr h₀]
  apply add_le_add (pow_le_pow_left₀ hp hq 2)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←sq_abs (z / _),←sq_abs ((-6/5:ℝ) / _)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div,abs_div,abs_of_pos hd,abs_of_pos (den_positive hr hz)]
  exact div_le_div₀ (abs_nonneg _) (by norm_num; exact hz) hd hm

lemma inverse_le (hr : 47/10 ≤ r) : 1/r ≤ potential r := by
  have he := (extremes hr (by norm_num : |(0:ℝ)| ≤ 6/5)).1
  rw [show 1/r = mean r 0 by unfold mean; ring]
  exact he

end Early

end Burrau

end ThreeBody.Space
