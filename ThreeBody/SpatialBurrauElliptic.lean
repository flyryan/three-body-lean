module

public import ThreeBody.SpatialBurrauConicLimits

/-! # The limiting relative orbit is elliptic and nonradial -/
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

variable {A : E}

/-- An ellipse with one focus at the origin, specified by its normal,
eccentricity vector and semilatus rectum. -/
structure Elliptic (A B : E) : Prop where
  pole : 1/5 < |A 2|
  transverse : ⟪A,B⟫ = 0
  shape : ‖B‖ < 997/1000

def locus (A B : E) := {X : E | ⟪A,X⟫ = 0 ∧ ‖X‖+⟪B,X⟫ = ‖A‖^2/9}

lemma h_component (f : ℝ → Triple3) (t : ℝ) :
    hVec f t 2 = turn (f t) (deriv f t) := rfl

lemma Launch.pole_lower (h : Launch f D T) (ha : Approaches (hVec f) T A) :
    1/5 < |A 2| := by
  have hl := h.departure.rotation
  rw [←h_component] at hl
  have hc := ha.2 T le_rfl
  rw [sub_self,add_zero,norm_sub_rev] at hc
  have h' : |hVec f T 2-A 2| ≤ ‖hVec f T-A‖ := PiLp.norm_apply_le (hVec f T-A) 2
  linarith only [hl,hc,h',abs_sub_abs_le_abs_sub (hVec f T 2) (A 2)]

lemma Launch.final_identity (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (ha : Approaches (hVec f) T A) (hb : Approaches (eVec f) T B)
    (hv : Tendsto (fun t => binaryEnergy (f t) (deriv f t)) atTop (𝓝 e)) :
    ‖B‖^2 = 1 + e*‖A‖^2/90 := by
  apply tendsto_nhds_unique (hb.1.norm.pow 2)
  apply (((hv.mul (ha.1.norm.pow 2)).div_const 90).const_add 1).congr'
  filter_upwards [eventually_ge_atTop T] with t ht
  have hx := (h.continue (h.forever H ht) ht).inside.1
  exact (ecc_energy (P:=f t) (by linarith only [hx]) (deriv f t)).symm

theorem Launch.elliptic (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (ha : Approaches (hVec f) T A) (hb : Approaches (eVec f) T B) :
    Elliptic A B := by
  have hp := h.pole_lower ha
  refine ⟨hp,?_,?_⟩
  · apply tendsto_nhds_unique (ha.1.inner (𝕜:=ℝ) hb.1)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun t => (moment_ecc (pair (f t)) (pair (deriv f t))).symm)
  obtain ⟨U,hu,hv,_⟩ := h.velocity_limit H
  have hi := h.final_identity H ha hb (h.energy_limit H hv)
  obtain ⟨j,hj,hf⟩ := h.energy
  have h₀ := (hf.laws T h.time).regular h.ordinary
  have h₁ := (H.flight.laws T h.time).regular h.ordinary
  have he : masses.energyOf Q V - 9/8*‖U‖^2 < -14 := by
    linarith only [h₀.1,h₁.1,hj,pow_le_pow_left₀ (by norm_num) hu 2]
  have hn : 1/5 < ‖A‖ := hp.trans_le (PiLp.norm_apply_le A 2)
  have hn' := pow_le_pow_left₀ (by norm_num) hn.le 2
  have h₃ := mul_le_mul_of_nonneg_right he.le (sq_nonneg ‖A‖)
  by_contra! hh
  linarith only [hi,hn',h₃,pow_le_pow_left₀ (by norm_num) hh 2]

end Burrau

end ThreeBody.Space
