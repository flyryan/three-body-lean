module

public import ThreeBody.SpaceFlyoutShootBarrier

/-! # Strict sign from vanishing final spin and recurring positive torque at a zero -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

lemma persistent_zero {J B : ℝ → ℝ} (hd : ∀ u ≥ 0, HasDerivAt J (B u) u)
    (hi : Tendsto J atTop (𝓝 0))
    (hb : ∀ u ≥ 0, -(1/(100+u)^2)*|J u| ≤ B u) (ht : 0 ≤ t) (hz : J t = 0)
    (hs : t ≤ s) : J s = 0 := by
  let P := fun u => J u / factor u
  let R := fun u => (B u * factor u - J u * (1/(100+u)^2))/(factor u)^2
  have hp (u : ℝ) (hu : 0 ≤ u) : HasDerivAt P (R u) u :=
    (hd u hu).div (factor_rate hu) (factor_pos hu).1.ne'
  have hm : MonotoneOn P (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=R) (convex_Ici _)
      (fun u hu => (hp u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hp u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have hx : 0 ≤ u := interior_subset hu
    have hj := side hd hi hb hx
    have he := hb u hx
    rw [abs_of_nonpos hj,neg_mul_neg] at he
    apply div_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    have hy : 1/(100+u)^2 * J u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hj
    rw [mul_comm (J u)]
    exact (le_mul_of_le_one_right hy (factor_pos hx).2.le).trans
      (mul_le_mul_of_nonneg_right he (factor_pos hx).1.le)
  have hh := hm (show t ∈ Ici 0 from ht) (show s ∈ Ici 0 from ht.trans hs) hs
  simp only [P,hz,zero_div] at hh
  rw [le_div_iff₀ (factor_pos (ht.trans hs)).1,zero_mul] at hh
  exact le_antisymm (side hd hi hb (ht.trans hs)) hh

lemma strict_side {J B : ℝ → ℝ} (hd : ∀ u ≥ 0, HasDerivAt J (B u) u)
    (hi : Tendsto J atTop (𝓝 0))
    (hb : ∀ u ≥ 0, -(1/(100+u)^2)*|J u| ≤ B u)
    (ht : 0 ≤ t) (hp : ∃ u > t, J u = 0 → 0 < B u) : J t < 0 := by
  refine (side hd hi hb ht).lt_of_ne ?_
  intro hz
  obtain ⟨u,hu,h⟩ := hp
  have he := persistent_zero hd hi hb ht hz hu.le
  obtain ⟨s,hs,hy⟩ := rises (hd _ (ht.trans hu.le)) (h he) (lt_add_one u)
  rw [he,persistent_zero hd hi hb ht hz (hu.trans hs.1).le] at hy
  exact (lt_irrefl _ hy)

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
