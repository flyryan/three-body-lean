module

public import ThreeBody.SpatialShearSphere

/-! # Uniform validity over the whole sphere on both sides of zero energy -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


lemma dot_range (hp : 1 ≤ p) (hs : Surface p x) :
    0 ≤ ⟪base,x⟫ ∧ ⟪base,x⟫ ≤ width p := by
  have hw := width_pos hp
  have he := (surface_eq hp x).mp hs
  have hh := moment_norm base x
  rw [base_norm,he] at hh
  have hd : ⟪base,x⟫^2 ≤ width p*⟪base,x⟫ := by
    linarith only [hh,sq_nonneg ‖moment base x‖]
  exact ⟨nonneg_of_mul_nonneg_right (by rw [←he];positivity) hw,
    by nlinarith only [hd,hw]⟩

lemma size_bounds (hp : 1 ≤ p) (hq : p ≤ 2) (hs : Surface p x) :
    ‖x‖ ≤ 1/250 ∧ ‖moment base x‖ ≤ 1/500 := by
  have hw := width_pos hp
  have hb : width p ≤ 1/250 := by unfold width;linarith only [hq]
  have he := (surface_eq hp x).mp hs
  obtain ⟨_,hd⟩ := dot_range hp hs
  constructor
  · apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1/250)
    rw [he]
    exact (mul_le_mul_of_nonneg_left hd hw.le).trans
      (by rw [←sq]; exact pow_le_pow_left₀ hw.le hb 2)
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1/500)
  rw [moment_norm,base_norm,he]
  linarith only [sq_nonneg (width p/2-⟪base,x⟫),pow_le_pow_left₀ hw.le hb 2]

theorem profile (hp : 1 ≤ p) (hq : p ≤ 2) (h : Level p V) :
    Profile p ‖spin lineUp V‖ V := by
  have hs := ((level_iff hp).mp h).1
  have h₁ := (size_bounds hp hq hs).1
  have h₂ := (size_bounds hp hq hs).2
  have hb := (dot_range hp hs).2
  have h₃ : ⟪base,pair V⟫ ≤ 1/250 := by unfold width at hb;linarith only [hq,hb]
  have hd : outward V = p-⟪base,pair V⟫/1368 := by
    rw [outward,resolved h,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,base_norm]
    ring
  have hv : 0 < outward V := by linarith only [hp,hd,h₃]
  have hh : p^2 ≤ outward V^2+1/100 := by
    rw [hd]
    linarith only [sq_nonneg ⟪base,pair V⟫,
      mul_le_mul hq h₃ (dot_range hp hs).1 (by norm_num)]
  refine ⟨?_,h.1.rotation.trans (home p),by rw [abs_norm],by linarith only [h₁],?_,
    hv,by nlinarith only [hh,hp],hh⟩
  · rw [h.1.energy,←initial_zero,energy]
  rw [abs_norm,spin,vector_pair]
  exact h₂

end Example

end Tidal.Shear

end ThreeBody.Space
