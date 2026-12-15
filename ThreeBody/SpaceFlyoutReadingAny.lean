module

public import ThreeBody.SpaceFlyoutRay

/-! # An all-energy observation rule with four strict comparisons -/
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
/-- A single reading at arbitrary energy. The variable q is the radial
speed of A relative to the BC center of mass. -/
structure Reading (M : Masses) (e r R q : ℝ) : Prop where
  size : 2*r < R
  out : 0 < q
  fast : 4*Detection.gravity M < q^2*R
  surplus : 4*Ejection.weight M < (outerMass M*q^2-2*e)*R

def Signal (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop :=
  Reading M e (innerRadius (f t)) (rho M f t) (radialSpeed M f t)

lemma Signal.opens (i : Signal M e f T) : Opening M e (rho M f T / 2) f T := by
  have hi : innerRadius (f T) < rho M f T / 2 := by linarith only [Reading.size i]
  have h : 0 < rho M f T / 2 := (norm_nonneg _).trans_lt hi
  have he : clearance M (rho M f T / 2) f T = rho M f T / 2 :=
    sub_half _
  refine ⟨hi,⟨he.symm ▸ h,Reading.out i,?_⟩,?_⟩
  · rw [he,div_lt_iff₀ h]
    linarith only [Reading.fast i]
  rw [Ejection.reserve,he]
  have hw := Reading.surplus i
  rw [←total_weight] at hw
  have hr : 0 < rho M f T := by linarith only [h]
  field_simp
  linarith only [hw]

lemma Signal.departure (i : Signal M e f T) (H : Journey M e D f) (ht : T ∈ D) :
    ∃ v, v^2 = radialSpeed M f T^2 - 4*Detection.gravity M / rho M f T ∧
      Tail M e (rho M f T / 2) D f T v := by
  obtain ⟨v,hv,h⟩ := i.opens.departure H ht
  refine ⟨v,?_,h⟩
  rw [hv,Ejection.reserve,clearance,sub_half]
  ring

theorem Signal.outcome (i : Signal M e f T) (H : Journey M e D f) (ht : T ∈ D) :
    Outcome D f := by
  obtain ⟨_,_,h⟩ := i.departure H ht
  exact h.outcome

lemma enough (hv : 0 < v) (he : 2*e < outerMass M*v^2)
    (hq : v < radialSpeed M f t) (hr : innerRadius (f t) ≤ B)
    (hb : 2*B < rho M f t) (hg : 4*Detection.gravity M/v^2 < rho M f t)
    (hw : 4*Ejection.weight M/(outerMass M*v^2-2*e) < rho M f t) :
    Signal M e f t := by
  have hx : 0 ≤ rho M f t := norm_nonneg _
  have hz := pow_le_pow_left₀ hv.le hq.le 2
  refine ⟨(mul_le_mul_of_nonneg_left hr two_pos.le).trans_lt hb,hv.trans hq,?_,?_⟩
  · have h₁ := (div_lt_iff₀' (sq_pos_of_pos hv)).mp hg
    exact h₁.trans_le (mul_le_mul_of_nonneg_right hz hx)
  have h₂ := (div_lt_iff₀' (sub_pos.mpr he)).mp hw
  exact h₂.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left hz (outer_pos M).le) le_rfl) hx)

theorem Tail.eventual (i : Tail M e L D f T v) :
    ∀ᶠ t in atTop, t ∈ D ∧ Signal M e f t := by
  filter_upwards [eventually_ge_atTop T,i.farther.eventually (eventually_gt_atTop (2*L)),
    i.farther.eventually (eventually_gt_atTop (4*Detection.gravity M/v^2)),
    i.farther.eventually (eventually_gt_atTop (4*Ejection.weight M/(outerMass M*v^2-2*e)))]
    with t ht ha hb hc
  exact ⟨i.future ht,enough i.pace i.extra (i.speed _ ht) (i.short _ ht).le ha hb hc⟩

end BoundedPair
end Tidal

end ThreeBody.Space
