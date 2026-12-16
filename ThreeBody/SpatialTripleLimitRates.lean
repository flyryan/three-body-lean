module

public import ThreeBody.SpatialTripleLimitReference

/-! # Two comparison functions for the errors in speed and position -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {d : ℝ}

def vLimit (G d u : ℝ) := 7*d*closing G u/(8*(radius G u)^2)
def xLimit (G d u : ℝ) := d/16 + 7*d/(8*radius G u)

namespace Range
variable (h : Range G)
include h

lemma rising (ht : t<date G) :
    HasDerivAt (xLimit G d) (vLimit G d t) t := by
  have hr := h.size_pos ht
  have ha := (h.falling ht).const_mul 8
  convert ((hasDerivAt_const t (7*d)).div ha (by positivity)).const_add (d/16) using 1
  · rfl
  unfold vLimit
  field_simp
  ring

lemma growth (ht : t<date G) (hd : 0≤d) :
    G*(d/radius G t)/(8*(radius G t)^3) ≤ deriv (vLimit G d) t ∧
      HasDerivAt (vLimit G d) (deriv (vLimit G d) t) t := by
  have hr := h.size_pos ht
  obtain ⟨a,ha,hb⟩ := h.faster ht
  have hc := ((hb.const_mul (7*d)).div (((h.falling ht).pow 2).const_mul 8)
    (by simp only [Pi.pow_apply]; positivity))
  simp only [Pi.pow_apply,Pi.div_def] at hc
  unfold vLimit
  rw [hc.deriv]
  refine ⟨?_,hc⟩
  have hw := h.moving ht
  norm_num
  field_simp
  nlinarith only [mul_nonneg hd (sub_nonneg.mpr hw),
    mul_nonneg (mul_nonneg hd ha) (sq_nonneg (radius G t))]

lemma smaller (ht : t<date G) (h₀ : 0≤t) (hd : 0<d) :
    xLimit G d t < d/radius G t := by
  have hr := h.size_pos ht
  have he := h.anti h.time ht h₀
  rw [h.start_radius] at he
  unfold xLimit
  field_simp
  nlinarith only [hd,mul_le_of_le_one_right hd.le he]

end Range

lemma fence {g : ℝ → Triple3} {B : ℝ → ℝ} (ha : ‖g 0‖≤B 0)
    (hb : ∀ u ∈ Icc 0 t, ∃ v : ℝ, HasDerivAt B v u ∧
      ∃ z : Triple3, HasDerivAt g z u ∧ ‖z‖≤v) :
    ∀ u ∈ Icc 0 t, ‖g u‖≤B u := by
  have hh (u : ℝ) (hu : u∈Icc 0 t) : HasDerivAt B (deriv B u) u ∧
      HasDerivAt g (deriv g u) u ∧ ‖deriv g u‖≤deriv B u := by
    obtain ⟨v,hv,z,hz,he⟩ := hb u hu
    rw [hv.deriv,hz.deriv]
    exact ⟨hv,hz,he⟩
  intro u hu
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun v hv => (hh v hv).2.1.continuousAt.continuousWithinAt)
    (fun v hv => (hh v (Ico_subset_Icc_self hv)).2.1.hasDerivWithinAt) ha
    (fun v hv => (hh v hv).1.continuousAt.continuousWithinAt)
    (fun v hv => (hh v (Ico_subset_Icc_self hv)).1.hasDerivWithinAt)
    (fun v hv => (hh v (Ico_subset_Icc_self hv)).2.2) hu

end TripleLimit
end ThreeBody.Space
