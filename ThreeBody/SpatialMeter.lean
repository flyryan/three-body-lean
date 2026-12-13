module

public import ThreeBody.Spatial
public import ThreeBody.SpaceSphereMap
public import ThreeBody.SpaceSphereAnalytic

/-! # The time change from complete raw motion to a polynomial vector field -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

def scaleRate (M : Masses) (e : ℝ) (p : Phase) (T : ℝ) :=
  β M e p / (R p * height p T ^ 7)

def reading (M : Masses) (e : ℝ) (z : ℝ → Phase) (u : ℝ) :=
  scaleRate M e (z u) (clock M e z u)

def meter (M : Masses) (e : ℝ) (z : ℝ → Phase) (u : ℝ) :=
  ∫ s in (0:ℝ)..u, reading M e z s

def curve (M : Masses) (e : ℝ) (z : ℝ → Phase) (u : ℝ) :=
  pack (z u) (clock M e z u)

lemma meter_zero (M : Masses) (e : ℝ) (z : ℝ → Phase) : meter M e z 0 = 0 := by
  simp [meter]

lemma scaleRate_mul (M : Masses) (e T : ℝ) (hp : 0 < R p) :
    scaleRate M e p T * (R p * height p T ^ 7) = β M e p :=
  div_mul_cancel₀ _ (mul_pos hp (pow_pos (height_pos p T) _)).ne'

namespace Run
variable (H : Run M e z)
include H

theorem reading_pos (u : ℝ) : 0 < reading M e z u :=
  div_pos (β_pos _ _ _) (mul_pos (H.full u).1 (pow_pos (height_pos _ _) _))

lemma reading_cont : Continuous (reading M e z) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hc := height_continuous.comp (H.full.cont.prodMk H.clock_cont)
  simp only [Function.comp_def] at hc
  unfold reading scaleRate
  exact (H.factor u).div (((R_continuous.comp H.full.cont).mul (hc.pow 7)).continuousAt)
    (mul_pos (H.full u).1 (pow_pos (height_pos _ _) 7)).ne'

lemma meter_deriv (u : ℝ) : HasDerivAt (meter M e z) (reading M e z u) u :=
  intervalIntegral.integral_hasDerivAt_right (H.reading_cont.intervalIntegrable _ _)
    (H.reading_cont.stronglyMeasurableAtFilter _ _) H.reading_cont.continuousAt

lemma meter_cont : Continuous (meter M e z) :=
  continuous_iff_continuousAt.mpr fun u => (H.meter_deriv u).continuousAt

theorem meter_strict : StrictMono (meter M e z) :=
  strict_clock H.meter_deriv (fun u => (H.reading_pos u).le)
    (fun _ => Eventually.of_forall H.reading_pos)

end Run

end ThreeBody.Space
