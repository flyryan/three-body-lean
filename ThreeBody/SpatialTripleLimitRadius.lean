module

public import ThreeBody.SpatialTripleLimitAccel

/-! # The size and inward speed on the reference fall -/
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

def potential (G : ℝ) := G/√2*√18
def radius (G t : ℝ) := radiusIn (9-G/√2) (potential G) (date G) t/√18
def closing (G t : ℝ) := -speedIn (9-G/√2) (potential G) (date G) t/√18
def fall (G t : ℝ) : Triple3 := radius G t • here

structure Range (G : ℝ) : Prop where
  pos : 0<G
  high : G≤9*√2

namespace Range
variable (h : Range G)
include h

lemma nonnegative : 0≤9-G/√2 := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr h.high)

lemma strong : 0<potential G := by have := h.pos;unfold potential;positivity

lemma time : 0<date G := lt_of_lt_of_le (by norm_num) (bounds h.pos h.high).1

lemma size_pos (ht : t<date G) : 0<radius G t :=
  div_pos (radiusIn_pos h.nonnegative h.strong ht) (by positivity)

lemma down (ht : t<date G) : 0<closing G t := by
  have he := h.nonnegative
  have hk := h.strong
  have hh := radiusIn_pos he hk ht
  rw [closing,speedIn,neg_neg,escapeSpeed]
  positivity

lemma falling (ht : t<date G) : HasDerivAt (radius G) (-closing G t) t := by
  rw [closing,neg_div,neg_neg]
  exact (radiusIn_deriv h.nonnegative h.strong ht).div_const (√18)

lemma faster (ht : t<date G) :
    ∃ a : ℝ, 0≤a ∧ HasDerivAt (closing G) a t := by
  refine ⟨_,?_,(speedIn_deriv h.nonnegative h.strong ht).neg.div_const _⟩
  have hk := h.strong
  rw [neg_neg]
  positivity

lemma moving (ht : t<date G) : G ≤ 14*radius G t*(closing G t)^2 := by
  have he := h.nonnegative
  have hk := h.strong
  have hh := radiusIn_pos he hk ht
  have hs := speedIn_energy he hk ht
  have hg : 9*√2≤14 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hb : 18*G*√18≤28*potential G := by
    have h₀ : 18*G≤28*(G/√2) := by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hg h.pos.le]
    unfold potential
    rw [←mul_assoc 28]
    exact mul_le_mul_of_nonneg_right h₀ (by positivity)
  rw [radius,closing,div_pow,neg_sq,sq_sqrt (by norm_num)]
  generalize 9-G/√2=e at *
  field_simp
  linarith only [hb,hs,mul_nonneg he hh.le]

lemma anti : AntitoneOn (radius G) (Iio (date G)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Iio _) (fun x hx =>
    (h.falling hx).continuousAt.continuousWithinAt) (fun x hx =>
    (h.falling (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(h.falling (interior_subset hx)).deriv]
  exact (neg_neg_of_pos (h.down (interior_subset hx))).le

end Range

end TripleLimit
end ThreeBody.Space
