module

public import ThreeBody.SpatialSizeDeadline
public import ThreeBody.ShapeMinimum

/-! # A clock comparison without any angular momentum hypothesis -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

/-- A lower bound for the physical derivative of the radial pairing. -/
def slope (e : ℝ) := max e (2*e)

lemma slope_bound (H : Run M e z) (hc : Clear z t) :
    slope e ≤ M.spread (vel M (z t))/2 + e := by
  have he := (H.valid t).energyOf hc
  unfold Masses.energyOf at he
  have hp := Sundman.binding_pos M ((H.valid t).ordinary.mpr hc)
  have hn : 0 ≤ M.spread (vel M (z t)) := by
    obtain ⟨F,h⟩ := M.exists_euler
    rw [M.spread_eq h]
    positivity
  exact max_le (by linarith only [hn]) (by linarith only [he,hp])

lemma radial_line (H : Run M e z) (ht : 0 ≤ t) :
    radial (z 0) + slope e * clock M e z t ≤ radial (z t) := by
  let f := fun s => radial (z s) - slope e * clock M e z s
  have hh : Continuous f :=
    (radial_continuous.comp H.full.cont).sub (continuous_const.mul H.clock_cont)
  have hm : f 0 ≤ f t := by
    apply (H.pieces t).compare le_rfl le_rfl ht hh.continuousOn
    intro u _ hc
    refine ⟨_,?_,(radial_rate H hc).sub ((H.clock_deriv u).const_mul (slope e))⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (slope_bound H hc) (tick_nn _ _ _))
  dsimp only [f] at hm
  rw [clock_zero] at hm
  linarith only [hm]

/-- The quadratic estimate remains true at and after any binary contacts. -/
theorem parabola (H : Run M e z) (ht : 0 ≤ t) :
    inertia M (z 0) + 2*radial (z 0)*clock M e z t + slope e * clock M e z t ^ 2 ≤
      inertia M (z t) := by
  let f := fun s => inertia M (z s) - 2*radial (z 0)*clock M e z s - slope e*clock M e z s^2
  have hh : Continuous f :=
    (((inertia_cont M).comp H.full.cont).sub
      (continuous_const.mul H.clock_cont)).sub (continuous_const.mul (H.clock_cont.pow 2))
  have hm : f 0 ≤ f t := by
    apply (H.pieces t).compare le_rfl le_rfl ht hh.continuousOn
    intro u hu hc
    have h := H.clock_deriv u
    refine ⟨_,?_,((H.inertia_rate hc).sub (h.const_mul (2*radial (z 0)))).sub
      ((h.pow 2).const_mul (slope e))⟩
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [mul_le_mul_of_nonneg_right (radial_line H hu.1.le) (tick_nn M e (z u))]
  dsimp only [f] at hm
  rw [clock_zero] at hm
  linarith only [hm]

lemma radial_reverse (p : Phase) : radial (rev p) = -radial p := by
  simp only [radial,rev_apply,Prod.fst_neg,Prod.snd_neg,inner_neg_right]
  ring

theorem signed_parabola (H : Run M e z) (t : ℝ) :
    inertia M (z 0) + 2*radial (z 0)*clock M e z t + slope e * clock M e z t ^ 2 ≤
      inertia M (z t) := by
  rcases le_total 0 t with ht|ht
  · exact parabola H ht
  have h := parabola H.past (neg_nonneg.mpr ht)
  have hi (p : Phase) : inertia M (rev p) = inertia M p := rfl
  simp only [clock_rewind,rewind,neg_zero,neg_neg,hi,radial_reverse,neg_sq] at h
  linarith only [h]

end Horizon

end ThreeBody.Space
