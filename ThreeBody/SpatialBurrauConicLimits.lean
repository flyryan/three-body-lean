module

public import ThreeBody.SpatialBurrauConicBounds

/-! # Limiting plane and eccentricity vectors with an explicit error -/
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

def hVec (F : ℝ → Triple3) (t : ℝ) : E := moment (pair (F t)) (pair (deriv F t))

def eVec (F : ℝ → Triple3) (t : ℝ) : E := ecc (pair (F t)) (pair (deriv F t))

/-- A quantitative approach to a limiting vector. -/
def Approaches (G : ℝ → E) (T : ℝ) (A : E) : Prop :=
  Tendsto G atTop (𝓝 A) ∧ ∀ t ≥ T, ‖A-G t‖ ≤ 24/(28+(t-T))^2

lemma approaches_of_tide {G : ℝ → E}
    (h : ∀ a ≥ T, ∃ b, HasDerivAt G b a ∧ ‖b‖ ≤ 48/(28+(a-T))^3) :
    ∃ A, Approaches G T A := by
  have ht := (horizon_clock T).atTop_pow₀ (by norm_num : (2:ℕ) ≠ 0)
  apply remaining (ht.const_div_atTop 24)
  intro a ha
  obtain ⟨b,hb,hc⟩ := h a ha
  have h₀ := sub_nonneg.mpr ha
  refine ⟨by positivity,_,_,hb,inverse_square_tail ha,?_⟩
  rwa [neg_neg]

lemma Stretch.pair_motion (h : Stretch f T t) :
    HasDerivAt (fun a => pair (f a)) (pair (deriv f t)) t ∧
    HasDerivAt (fun a => pair (deriv f a)) (tide (f t)-(9:ℝ) • pull (pair (f t))) t := by
  have hx := right_mem_Icc.mpr h.time
  rw [←inner_law]
  exact ⟨pair_deriv (h.velocity t hx),pair_deriv (h.force t hx)⟩

lemma Stretch.element_rates (h : Stretch f T t) :
    (∃ b, HasDerivAt (hVec f) b t ∧ ‖b‖ ≤ 48/(28+(t-T))^3) ∧
    (∃ b, HasDerivAt (eVec f) b t ∧ ‖b‖ ≤ 48/(28+(t-T))^3) := by
  obtain ⟨hu,hv⟩ := h.pair_motion
  have hx := right_mem_Icc.mpr h.time
  have hr : 0 < ‖pair (f t)‖ := by linarith only [h.inside.1]
  have hh := changes (h.region t hx) (sub_nonneg.mpr h.time) (h.conserved t hx)
  exact ⟨⟨_,moment_rate hu hv,hh.1⟩,⟨_,ecc_rate hr hu hv,hh.2⟩⟩

theorem Launch.elements (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    ∃ A B, Approaches (hVec f) T A ∧ Approaches (eVec f) T B := by
  have hx (a : ℝ) (ha : T ≤ a) := (h.continue (h.forever H ha) ha).element_rates
  obtain ⟨A,ha⟩ := approaches_of_tide (fun a h => (hx a h).1)
  obtain ⟨B,hb⟩ := approaches_of_tide (fun a h => (hx a h).2)
  exact ⟨A,B,ha,hb⟩

end Burrau

end ThreeBody.Space
