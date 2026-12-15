module

public import ThreeBody.SpaceFlyoutRay

/-! # A stronger Lagrange–Jacobi bound on any interval with a bounded pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
variable {z : ℝ → Phase}

/-- The binding energy of the pair gives a uniform gain over 2e,
without an assumption on the velocity of either component. -/
lemma boost (H : Run M e z) (hc : Clear z t) (hb : innerRadius (pos M (z t)) ≤ B) :
    2*e + binding M/B ≤ M.spread (vel M (z t))/2 + e := by
  have he := (H.valid t).energyOf hc
  have hp : 0 < innerRadius (pos M (z t)) :=
    norm_pos_iff.mpr ((ordinary_edges _).mp ((H.valid t).ordinary.mpr hc)).2.1
  have hi := div_le_div_of_nonneg_left (binding_pos M).le hp hb
  have hg := M.grav
  have ha := M.h₁
  have hm := M.h₂
  have hn := M.h₃
  have hw : binding M / innerRadius (pos M (z t)) ≤ M.binding (pos M (z t)) := by
    unfold Masses.binding binding innerRadius pair
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  unfold Masses.energyOf at he
  linarith only [he,hi,hw]

/-- Comparison starting at an arbitrary nonnegative point of the regularized clock. -/
lemma radial_gain (H : Run M e z) (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : ∀ u ∈ Icc s t, innerRadius (pos M (z u)) ≤ B) :
    radial (z s) + (2*e + binding M/B) * (clock M e z t-clock M e z s) ≤ radial (z t) := by
  let k := 2*e + binding M/B
  let g := fun u => radial (z u) - k * clock M e z u
  have hh : Continuous g :=
    (radial_continuous.comp H.full.cont).sub (continuous_const.mul H.clock_cont)
  have hm : g s ≤ g t := by
    apply (H.pieces t).compare hs le_rfl ht hh.continuousOn
    intro u hu hc
    refine ⟨_,?_,(Horizon.radial_rate H hc).sub ((H.clock_deriv u).const_mul k)⟩
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (boost H hc (hb u (Ioo_subset_Icc_self hu))) (tick_nn _ _ _))
  dsimp only [g,k] at hm
  linarith only [hm]

theorem inertia_gain (H : Run M e z) (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : ∀ u ∈ Icc s t, innerRadius (pos M (z u)) ≤ B) :
    inertia M (z s) + 2*radial (z s)*(clock M e z t-clock M e z s) +
      (2*e + binding M/B) * (clock M e z t-clock M e z s)^2 ≤ inertia M (z t) := by
  let k := 2*e + binding M/B
  let d := fun u => clock M e z u-clock M e z s
  let g := fun u => inertia M (z u) - 2*radial (z s)*d u - k*(d u)^2
  have hd : Continuous d := H.clock_cont.sub continuous_const
  have hh : Continuous g := (((inertia_cont M).comp H.full.cont).sub
    (continuous_const.mul hd)).sub (continuous_const.mul (hd.pow 2))
  have hm : g s ≤ g t := by
    apply (H.pieces t).compare hs le_rfl ht hh.continuousOn
    intro u hu hc
    have h := (H.clock_deriv u).sub_const (clock M e z s)
    refine ⟨_,?_,((H.inertia_rate hc).sub (h.const_mul (2*radial (z s)))).sub
      ((h.pow 2).const_mul k)⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,k]
    have hi := radial_gain (B:=B) H hs hu.1.le
      (fun w hw => hb w (Icc_subset_Icc_right hu.2.le hw))
    linarith only [mul_le_mul_of_nonneg_right hi (tick_nn M e (z u))]
  dsimp only [g,k,d] at hm
  linarith only [hm]

end BoundedPair
end Tidal

end ThreeBody.Space
