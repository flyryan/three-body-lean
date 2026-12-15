module

public import ThreeBody.SpaceFlyoutRadialSchedule

/-! # Depth of every late minimum and an exact contact test there -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
lemma Leg.areas (g : Leg M f) (ht : g.T ≤ t) :
    ‖BoundedPair.turn f t‖^2 + pairing f t ^2 =
      2*gm M*lengthAt f t + 2*instant M g.e f t*lengthAt f t^2 := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with h|h
  · rw [pairing_zero h.symm,BoundedPair.turn_zero h.symm,←h,norm_zero]
    ring
  rw [instant_eq (g.physical ht) (Ejection.outside_regular (g.separation_pos ht) h),
    specific,BoundedPair.turn,spin,moment_norm,pairing,
    show ‖pair (f t)‖ = lengthAt f t from rfl]
  field_simp
  ring

namespace Frequency
variable (g : Frequency M f)
include g

lemma spin_floor : ∀ᶠ t in atTop, ‖BoundedPair.turn f t‖^2 ≤ 2*gm M*lengthAt f t := by
  have hn := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos g.positive)) two_pos
  filter_upwards [g.late,(g.energy.limit (by decide)).eventually (gt_mem_nhds hn)] with t ht hi
  linarith only [g.areas ht,sq_nonneg (pairing f t),
    mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg (lengthAt f t))]

end Frequency

namespace Clock
variable (g : Clock M f)
include g

lemma closest : ∀ᶠ t in atTop, IsLocalMin (lengthAt f) t →
    ‖BoundedPair.turn f t‖^2 ≤ 2*gm M*lengthAt f t ∧
    gm M*lengthAt f t ≤ 2*‖BoundedPair.turn f t‖^2 ∧
    ‖BoundedPair.turn f t‖^2 = 2*gm M*lengthAt f t +
      2*instant M g.e f t*lengthAt f t^2 := by
  have hh : -(3*g.root^2)/4 < -(g.root^2)/2 := by
    linarith only [sq_pos_of_pos g.positive]
  filter_upwards [eventually_gt_atTop g.T,g.extrema_values,g.spin_floor,
    (g.energy.limit (by decide)).eventually (lt_mem_nhds hh)] with t ht hc hf he
  intro hm
  have hp : pairing f t = 0 := by
    have h := g.station ht (.inl hm)
    rw [Frequency.sine,mul_eq_zero] at h
    exact h.resolve_left (div_pos g.positive (gm_pos M)).ne'
  have ha := g.areas ht.le
  rw [hp,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at ha
  refine ⟨hf,?_,ha⟩
  have hu := hc.1 hm
  have hq : g.root^2 * lengthAt f t ≤ gm M := by
    have hi : 0 ≤ g.cosine t := (norm_nonneg _).trans hu.ge
    rw [Frequency.cosine,sub_nonneg,div_mul_eq_mul_div,
      div_le_iff₀ (gm_pos M),one_mul] at hi
    exact hi
  have hl : 0 ≤ lengthAt f t := norm_nonneg _
  linarith only [ha,mul_le_mul_of_nonneg_right he.le (sq_nonneg (lengthAt f t)),
    mul_le_mul_of_nonneg_right hq hl]

lemma impact_iff : ∀ᶠ t in atTop, IsLocalMin (lengthAt f) t →
    (pair (f t) = 0 ↔ BoundedPair.turn f t = 0) := by
  filter_upwards [g.closest] with t ht
  intro hm
  constructor
  · intro h
    exact BoundedPair.turn_zero (norm_eq_zero.mpr h)
  intro h
  have hi := (ht hm).2.1
  rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hi
  exact norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hi (gm_pos M)) (norm_nonneg _))

lemma depth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    IsLocalMin (lengthAt f) t → lengthAt f t * t^4 ≤ C := by
  have h := (g.spin_zero g.zero).norm
  obtain ⟨B,hB,hb⟩ := (h.mul h).const_mul (2/gm M)
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [g.closest,hb,eventually_gt_atTop (0:ℝ)] with t ht hh hp
  intro hm
  have hi : lengthAt f t ≤ 2/gm M * (‖BoundedPair.turn f t‖*‖BoundedPair.turn f t‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (gm_pos M)]
    linarith only [(ht hm).2.1]
  have hv := hi.trans ((le_abs_self _).trans hh)
  exact ((le_div_iff₀ (pow_pos hp 4)).mp hv).trans (by linarith)

end Clock

end RadialPhase
end Tidal

end ThreeBody.Space
