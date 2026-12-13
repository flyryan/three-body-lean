module

public import ThreeBody.ShapeReference
public import ThreeBody.RadialStart

/-! # Radial direct launches are exactly the equilateral ones -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {b : E} {T c : ℝ}

namespace Collapse
variable (H : Collapse M Q b T V)
include H

theorem radial_of_equilateral (hq : triangle Q) (heq : Uniform.equilateral Q) :
    Radial Q V (rate M Q V) := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,G,hx,hy,hv⟩ := H.project h
  have hB := Sundman.best h hq heq
  rw [← hx,← hy] at hB
  apply Radial.of_equality (Placement.size_pos M ⟨Q,hq⟩)
  rw [M.spread_eq h,M.spread_eq h V,M.inward_eq h,hv,
    (launch_values (D := F.frame) hx hy).2,← hx,← hy]
  simpa only [Euler.Path.I,Euler.Path.energy2,norm_neg] using (G.terminal_radial hB).le

/-- A noncollinear direct fall can start with no change of shape and
no rotation only from an equilateral triangle, even at negative energy. -/
theorem equilateral_of_radial (hq : triangle Q) (hr : Radial Q V c) :
    Uniform.equilateral Q := by
  obtain ⟨Z,hz,he⟩ := hq.equilateral_exists
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,G,hx,hy,hv⟩ := H.project h
  obtain ⟨ha,hb⟩ := hr.projected F
  rw [hv,← hx] at ha
  rw [hv,← hy] at hb
  have ht := G.radial_minimizes (Sundman.best h hz he) (c := c)
    (by simpa only [neg_smul,neg_inj] using ha)
    (by simpa only [neg_smul,neg_inj] using hb)
  apply (minimum_iff M (ordinary_triangle M hq)).mp
  rw [at_equilateral M (ordinary_triangle M hz) he,M.binding_eq h,M.binding_eq h Z,
    M.spread_eq h,M.spread_eq h Z,← hx,← hy]
  exact ht

theorem radial_iff (hq : triangle Q) :
    (∃ c, Radial Q V c) ↔ Uniform.equilateral Q :=
  ⟨fun ⟨_,h⟩ => H.equilateral_of_radial hq h,fun he => ⟨_,H.radial_of_equilateral hq he⟩⟩

/-- The strict kinetic inequality is an exclusion on given velocities. -/
theorem strict_kinetic (hq : triangle Q) (hne : ¬ Uniform.equilateral Q) :
    M.inward Q V ^ 2 < M.spread Q*M.spread V := by
  by_contra! hn
  exact hne (H.equilateral_of_radial hq
    (Radial.of_equality (Placement.size_pos M ⟨Q,hq⟩) hn))

end Collapse

namespace Placement
variable [ProperSpace E] (M : Masses) (x : Placement E)

theorem equilateral_floor (he : Uniform.equilateral x.val) :
    leastEnergy M x = -M.binding x.val := by
  have hf := at_equilateral M (ordinary_triangle M x.property) he
  have hu := upper_bound M x
  rw [hf,mul_div_cancel_right₀ _ (sqrt_pos.mpr (size_pos M x)).ne'] at hu
  exact le_antisymm hu (lower_bound M x)

theorem floor_iff : leastEnergy M x = -M.binding x.val ↔ Uniform.equilateral x.val := by
  refine ⟨fun h => ?_,equilateral_floor M x⟩
  obtain ⟨T,V,H,he⟩ := (range_iff M x 0 _).mpr h.le
  unfold Masses.energyOf at he
  exact H.equilateral_of_radial x.property (Radial.of_rest
    (show M.spread V ≤ 0 by linarith only [he]))

theorem strict_lower (hne : ¬ Uniform.equilateral x.val) :
    -M.binding x.val < leastEnergy M x :=
  (lower_bound M x).lt_of_ne (Ne.symm (mt (floor_iff M x).mp hne))

end Placement
end ThreeBody
