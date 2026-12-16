module

public import ThreeBody.SpatialTripleLimitSize

/-! # The remaining time measured by radius and speed -/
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

open Sundman.RadialSeries

lemma element_upper {e k : ℝ} (he : 0≤e) (hk : 0<k) (hx : 0≤x) :
    flightTime e k x ≤ x*element e k x := by
  have hu := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hx
    ((element_cont he hk).intervalIntegrable 0 x)
    (intervalIntegrable_const (c:=element e k x))
    (fun s hs => element_mono he hk hs.1 hx hs.2)
  simpa only [flightTime,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hu

namespace Range
variable (h : Range G)
include h

lemma time_factor (ht : t<date G) :
    (date G-t)∈Icc (2*(radius G t/closing G t)/3) (radius G t/closing G t) := by
  have he := h.nonnegative
  have hk := h.strong
  have hh := radiusIn_pos he hk ht
  have ha := distance_spec he hk (sub_pos.mpr ht)
  have hi : radius G t/closing G t =
      radiusIn (9-G/√2) (potential G) (date G) t*
        element (9-G/√2) (potential G) (radiusIn (9-G/√2) (potential G) (date G) t) := by
    rw [radius,closing,div_div_div_cancel_right₀ (by positivity),speedIn,neg_neg,
      ←element_inv he hk hh,div_inv_eq_mul]
  rw [hi,←ha.2]
  exact ⟨time_lower he hk hh.le,element_upper he hk hh.le⟩

lemma balance (ht : t<date G) :
    radius G t*(closing G t)^2 = ((9-G/√2)*radius G t+G/√2)/9 := by
  have hs := speedIn_energy h.nonnegative h.strong ht
  rw [radius,closing,div_pow,neg_sq,sq_sqrt (by norm_num)]
  unfold potential at *
  generalize 9-G/√2=e at *
  generalize G/√2=g at *
  field_simp
  linarith only [hs]

lemma energy_window (ht : t<date G) (h₀ : 0≤t) :
    1≤closing G t ∧ radius G t*(closing G t)^2≤1 := by
  have he := h.anti h.time ht h₀
  rw [h.start_radius] at he
  have hi := h.balance ht
  have hg : 0<G/√2 := div_pos h.pos (by positivity)
  constructor
  · have hh : 1≤(closing G t)^2 := by
      apply le_of_mul_le_mul_left _ (h.size_pos ht)
      nlinarith only [hi,mul_le_of_le_one_right hg.le he]
    nlinarith only [h.down ht,hh]
  linarith only [hi,mul_le_of_le_one_right h.nonnegative he]

end Range

end TripleLimit
end ThreeBody.Space
