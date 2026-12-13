module

public import ThreeBody.SpatialPositiveMotion

/-! # Two complementary estimates on the full inward portion of a run -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

def guard (e k I : ℝ) := 2*e*I+2*k*√I
def available (e k I r : ℝ) := guard e k I - r^2

lemma guard_pos (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < I) : 0 < guard e k I := by
  unfold guard
  positivity

theorem improving (H : Run M e z) (he : 0 ≤ e) (hk : k ≤ kappa M)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : radial (z t) ≤ 0) :
    available e k (inertia M (z s)) (radial (z s)) ≤
      available e k (inertia M (z t)) (radial (z t)) := by
  have hi := (inertia_cont M).comp H.full.cont
  apply (H.pieces t).compare hs le_rfl hst
    ((((continuous_const.mul hi).add
      (continuous_const.mul hi.sqrt)).sub
      ((radial_continuous.comp H.full.cont).pow 2)).continuousOn :
      ContinuousOn (fun t => available e k (inertia M (z t)) (radial (z t))) _)
  intro x hx hc
  have h₀ := (outward H he (hs.trans hx.1.le) hx.2.le).trans hr
  have h₁ := inertia_pos H x
  have h₂ := (div_le_iff₀ (sqrt_pos.mpr h₁)).mpr (hk.trans (binding H hc))
  have di := H.inertia_rate hc
  refine ⟨2*radial (z x)*(k/√(inertia M (z x))-
      (M.spread (vel M (z x))/2-e))*tick M e (z x),
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two h₀) (sub_nonpos.mpr h₂)) (tick_nn _ _ _),?_⟩
  convert! ((di.const_mul (2*e)).add
    ((di.sqrt h₁.ne').const_mul (2*k))).sub ((radial_rate H hc).pow 2) using 1
  field_simp
  ring

theorem descending (H : Run M e z) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : radial (z t) ≤ 0) :
    effective e (inertia M (z t)) (radial (z t)) ≤
      effective e (inertia M (z s)) (radial (z s)) := by
  have ci := (inertia_cont M).comp H.full.cont
  have cr := radial_continuous.comp H.full.cont
  have cc : Continuous (fun t => -effective e (inertia M (z t)) (radial (z t))) :=
    (((cr.pow 2).sub (continuous_const.mul ci)).div
      (continuous_const.mul ci.sqrt) (fun t =>
        (mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr (inertia_pos H t))).ne')).neg
  apply neg_le_neg_iff.mp
  apply (H.pieces t).compare hs le_rfl hst cc.continuousOn
  intro x hx hc
  have h₀ := (outward H he (hs.trans hx.1.le) hx.2.le).trans hr
  have h₁ := inertia_pos H x
  have h₂ : radial (z x)^2 ≤ inertia M (z x) * M.spread (vel M (z x)) := by
    rw [←(H.valid x).radial_eq hc]
    exact radial_sq h₁ _
  have di := H.inertia_rate hc
  rw [mul_assoc] at di
  refine ⟨_,?_,(effective_rate (I := fun t => inertia M (z t))
    (R := fun t => radial (z t)) (d := tick M e (z x)) (v := M.spread (vel M (z x)))
    (e := e) (t := x) h₁ di (radial_rate H hc)).neg⟩
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₀
      (sub_nonneg.mpr h₂)) (tick_nn _ _ _)) (by positivity))

end PositiveTime

end Horizon

end ThreeBody.Space
