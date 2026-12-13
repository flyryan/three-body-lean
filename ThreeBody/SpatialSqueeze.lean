module

public import ThreeBody.SpatialReserve

/-! # A monotone ratio while the triangle is small -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def inwardSq (j r : ℝ) := j + (min r 0)^2

lemma inward_pos (hj : 0 < j) (r : ℝ) : 0 < inwardSq j r := by
  unfold inwardSq
  positivity

lemma inward_deriv (j r : ℝ) : HasDerivAt (inwardSq j) (2*min r 0) r := by
  have hl (s : ℝ) (hs : s ≤ 0) : inwardSq j s = j + s^2 := by
    rw [inwardSq,min_eq_left hs]
  have hr (s : ℝ) (hs : 0 ≤ s) : inwardSq j s = j := by
    simp [inwardSq,min_eq_right hs]
  have dl (s : ℝ) : HasDerivAt (fun u : ℝ => j + u^2) (2*s) s := by
    simpa using ((hasDerivAt_id' s).pow 2).const_add j
  rcases lt_trichotomy r 0 with h|rfl|h
  · rw [min_eq_left h.le]
    exact (dl _).congr_of_eventuallyEq (eventually_of_mem (ge_mem_nhds h) fun u hu => hl u hu)
  · simp only [min_self,mul_zero]
    have h₁ : HasDerivWithinAt (inwardSq j) 0 (Iic 0) 0 :=
      (show HasDerivAt (fun u : ℝ => j + u^2) 0 0 by simpa using dl 0).hasDerivWithinAt.congr_of_mem
        (fun u hu => hl u hu) self_mem_Iic
    have h₂ : HasDerivWithinAt (inwardSq j) 0 (Ici 0) 0 :=
      (hasDerivAt_const 0 j).hasDerivWithinAt.congr_of_mem (fun u hu => hr u hu) self_mem_Ici
    exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  rw [min_eq_right h.le,mul_zero]
  exact (hasDerivAt_const _ j).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds h) fun u hu => hr u hu)

def cutoff (e j : ℝ) := j / (2 * (1 + |e|))

lemma cutoff_pos (e : ℝ) (hj : 0 < j) : 0 < cutoff e j := by
  unfold cutoff
  positivity

lemma ratio_sign {I K v : ℝ} (hI : 0 < I) (hj : 0 < j)
    (hv : 0 ≤ v) (ha : I ≤ cutoff e j) (hk : r^2 + 2*j ≤ I*K) :
    0 ≤ 2*r*v * (inwardSq j r)^2 -
      I * (2 * inwardSq j r * (2 * min r 0 * ((K/2+e)*v))) := by
  have hw := inward_pos hj r
  rcases le_total 0 r with hr|hr
  · rw [min_eq_right hr,mul_zero,zero_mul,mul_zero,mul_zero,sub_zero]
    positivity
  have hh := (le_div_iff₀ (by positivity : 0 < 2*(1+|e|))).mp ha
  have h : 0 ≤ I * (K + 2*e) - inwardSq j r := by
    rw [inwardSq,min_eq_left hr]
    linarith only [hk,hh,mul_le_mul_of_nonneg_left (neg_le_abs e) hI.le,hI]
  rw [min_eq_left hr]
  have hm := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hr) hv) hw.le) h
  linarith only [hm]

end Horizon

end ThreeBody.Space
