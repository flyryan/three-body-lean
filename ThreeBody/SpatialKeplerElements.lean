module

public import ThreeBody.SpatialKeplerFrequency
public import ThreeBody.SpatialKeplerRotation

/-! # Uniform bounds for the osculating frame and its eccentricity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

abbrev innerPos (f : ℝ → Triple3) (t : ℝ) := pair (f t)
abbrev innerVel (f : ℝ → Triple3) (t : ℝ) := pair (deriv f t)
abbrev external (M : Masses) (f : ℝ → Triple3) (t : ℝ) := Bounds.field M (f t)
abbrev firstAxis (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  axisU (gm M) (innerPos f t) (innerVel f t)
abbrev secondAxis (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  axisV (gm M) (innerPos f t) (innerVel f t)
abbrev firstLift (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  eccS (gm M) (innerPos f t) (innerVel f t)
abbrev secondLift (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  eccC (gm M) (innerPos f t) (innerVel f t)
abbrev angularRate (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  omega (gm M) (innerPos f t) (innerVel f t)

abbrev perturb {Y : Type} (p : ℝ → E → E → E → Y) (M : Masses)
    (f : ℝ → Triple3) (t : ℝ) :=
  p (gm M) (innerPos f t) (innerVel f t) (external M f t)

variable (h : Departure M f)
include h

lemma Departure.equations :
    ∀ᶠ t in atTop, HasDerivAt (innerPos f) (innerVel f t) t ∧
      HasDerivAt (innerVel f) (external M f t - gm M • pull (innerPos f t)) t := by
  filter_upwards [h.late] with t ht
  rw [show external M f t - gm M • pull (innerPos f t) =
    pair (M.accel (f t)) from (Bounds.relative _ _).symm]
  exact ⟨pair_deriv ht.1,pair_deriv ht.2⟩

lemma Departure.frame :
    ∀ᶠ t in atTop, Frame (firstAxis M f t) (secondAxis M f t) (firstLift M f t) (secondLift M f t) :=
  h.states.mono fun _ ht => ht.frame

lemma Departure.bounded :
    Decay 0 (firstAxis M f) ∧ Decay 0 (secondAxis M f) ∧
      Decay 0 (firstLift M f) ∧ Decay 0 (secondLift M f) := by
  refine ⟨limited (b:=1) ?_,limited (b:=1) ?_,limited (b:=1) ?_,limited (b:=1) ?_⟩
  · exact h.frame.mono fun _ ht => ht.bounds.1
  · exact h.frame.mono fun _ ht => ht.bounds.2.1
  · exact h.frame.mono fun _ ht => (Real.norm_eq_abs _).trans_le ht.bounds.2.2.1
  exact h.frame.mono fun _ ht => (Real.norm_eq_abs _).trans_le ht.bounds.2.2.2

lemma Departure.scales :
    Decay 0 (energyRoot M f) ∧ Decay 0 (fun t => (energyRoot M f t)⁻¹) := by
  obtain ⟨K,hK,hk⟩ := h.root_limit
  have hl := hk.limit (by decide)
  exact ⟨Decay.tendsto_bound hl,Decay.tendsto_bound (hl.inv₀ hK.ne')⟩

lemma Departure.ecc_bound :
    ∃ c : ℝ, c < 1 ∧ ∀ᶠ t in atTop, firstLift M f t ^2 + secondLift M f t ^2 ≤ c := by
  obtain ⟨K,hK,hk⟩ := h.root_limit
  have hj := h.bounds.angular
  have hg := gm_pos M
  refine ⟨1-(K/2*h.bounds.j/gm M)^2,sub_lt_self _ (by positivity),?_⟩
  filter_upwards [h.states,h.rotation,(hk.limit (by decide)).eventually
      (lt_mem_nhds (show K/2 < K by linarith only [hK]))] with t ht hr hv
  have hs := pow_le_pow_left₀ (show 0 ≤ K/2*h.bounds.j/gm M by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul hv.le hr hj.le ht.positive.le) hg.le) 2
  exact le_sub_iff_add_le.mpr ((add_le_add_right hs _).trans ht.eccentricity.le)

end Tidal.Scattering

end ThreeBody.Space
