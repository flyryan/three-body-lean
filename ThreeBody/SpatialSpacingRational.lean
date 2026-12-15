module

public import ThreeBody.SpatialSpacingEnvelope

/-! # Rational starting velocities can sample every limiting profile value -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {x : ℝ} (H : Curve φ)

lemma rational_place (n : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    ∃ u ∈ Ioo (0:ℝ) 1, x < u ∧ u < x + 1/((n:ℝ)+3) ∧ ∃ r : ℚ, place H n u = r := by
  have hw := positive_width H n
  have hi : place H n x < place H n (x+1/((n:ℝ)+3)) := by
    unfold place
    exact add_lt_add_right (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) hw) _
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hi
  let u := ((a:ℝ)-H.contact (n+1))/width H n
  have hl : x < u := (lt_div_iff₀ hw).mpr (by unfold place at ha;linarith only [ha])
  have hr : u < x+1/((n:ℝ)+3) :=
    (div_lt_iff₀ hw).mpr (by unfold place at ha';linarith only [ha'])
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3)
    (le_add_of_nonneg_left (show 0 ≤ (n:ℝ) by positivity))
  refine ⟨u,⟨hx.trans_lt hl,by linarith only [hu,hr,hh]⟩,hl,hr,a,?_⟩
  unfold place u
  rw [div_mul_cancel₀ _ hw.ne',add_sub_cancel]

theorem rational_series (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0:ℝ) 1) ∧ Tendsto u atTop (𝓝 x) ∧
      ∀ n, ∃ r : ℚ, place H n (u n) = r := by
  choose u hv h₀ h₁ hr using fun n => rational_place H n hx hu
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht := (hh.const_div_atTop 1).const_add x
  rw [add_zero] at ht
  exact ⟨u,hv,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (h₀ n).le) (fun n => (h₁ n).le),hr⟩

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
