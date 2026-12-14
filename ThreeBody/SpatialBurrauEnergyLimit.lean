module

public import ThreeBody.SpatialBurrauBoth

/-! # The final binding energy of the pair -/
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

/-- Mechanical energy of the inner pair in its own center-of-mass frame. -/
def binaryEnergy (P Z : Triple3) : ℝ :=
  10/9 * ‖pair Z‖^2 - 20/‖pair P‖

lemma decompose (P Z : Triple3) :
    binaryEnergy P Z = masses.energyOf P Z - 9/8 * ‖away Z‖^2 +
      12/‖P.2.1-P.1‖ + 15/‖P.2.2-P.1‖ := by
  rw [Masses.energyOf,relative_energy,Masses.binding]
  unfold binaryEnergy
  change _ = _ - (1*3*4/‖P.2.1-P.1‖ + 1*4*5/‖pair P‖ + 1*3*5/‖P.2.2-P.1‖)
    - 9/8 * ‖away Z‖^2 + 12/‖P.2.1-P.1‖ + 15/‖P.2.2-P.1‖
  ring

lemma Launch.outer_limits (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    Tendsto (fun t => ‖(f t).2.1-(f t).1‖) atTop atTop ∧
      Tendsto (fun t => ‖(f t).2.2-(f t).1‖) atTop atTop := by
  have hx (t : ℝ) (ht : T ≤ t) :=
    ((h.continue (h.forever H ht) ht).region t (right_mem_Icc.mpr ht)).bounds
  constructor
  · apply tendsto_atTop_mono' _ _ (horizon_clock T)
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hx t ht).1
  apply tendsto_atTop_mono' _ _ (horizon_clock T)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (hx t ht).2

/-- Subtract the limiting energy of the outgoing motion. The two exterior potential terms vanish. -/
theorem Launch.energy_limit (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (hu : Tendsto (fun t => away (deriv f t)) atTop (𝓝 U)) :
    Tendsto (fun t => binaryEnergy (f t) (deriv f t)) atTop
      (𝓝 (masses.energyOf Q V - 9/8*‖U‖^2)) := by
  obtain ⟨ha,hb⟩ := h.outer_limits H
  have eh : Tendsto (fun t => masses.energyOf (f t) (deriv f t)) atTop
      (𝓝 (masses.energyOf Q V)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    have hm := h.forever H ht
    have hd := (h.escape H).separation t ht
    exact ((H.flight.laws t hm).regular (hd.ordinary (by norm_num))).1.symm
  simp_rw [decompose]
  have h₀ := ((eh.sub ((hu.norm.pow 2).const_mul (9/8:ℝ))).add
    (ha.const_div_atTop 12)).add (hb.const_div_atTop 15)
  simpa only [add_zero] using h₀

end Burrau

end ThreeBody.Space
