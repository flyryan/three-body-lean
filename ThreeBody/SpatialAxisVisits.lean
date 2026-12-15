module

public import ThreeBody.SpatialAxisMinimum

/-! # A close approach in every four time units -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (innerMass outerMass inner_pos outer_pos)
open Detection (innerRadius outerRadius rho positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)
open Ejection.Line (pt flip)
open BoundedPair (lengthAt curve)

namespace Example
open BoundedPair (Tail Opening clearance)

namespace Control
variable (i : Control u D f)
include i

lemma concave (ht : 0 ≤ t) (hr : 0 < lengthAt f t) (hh : u^2 ≤ lengthAt f t) :
    BoundedPair.curve system (f t) (deriv f t) ≤ -(3/4) := by
  have hp : 0 < innerRadius (f t) := hr
  have hx := (i.inside t ht).le
  have hl : ‖spin (f t) (deriv f t)‖^2 / (innerRadius (f t))^3 ≤
      1/(innerRadius (f t))^2 := by
    rw [i.norm_sq (i.times ht)]
    exact (div_le_div_of_nonneg_right hh (pow_pos hp 3).le).trans_eq (by
      unfold lengthAt
      field_simp)
  have hn := one_div_le_one_div_of_le (pow_pos hp 2) (pow_le_pow_left₀ hp.le hx 2)
  rw [BoundedPair.curve,masses.1,div_eq_mul_one_div 2]
  linarith only [hl,hn,inward (i.symmetric ht) system]

lemma continuous : ContinuousOn (lengthAt f) (Ici 0) :=
  fun _ ht => ((pair_cont.continuousAt.comp (i.law ht).cont).norm).continuousWithinAt

/-- A close approach occurs in every open four-unit window, with no
delay depending on the transverse speed. -/
theorem visit (hs : 0 ≤ s) :
    ∃ t ∈ Ioo s (s+4), lengthAt f t = 0 ∨ lengthAt f t < u^2 := by
  by_contra! hn
  have hm := Ejection.midpoint_bound (k:=3/4) (by linarith : s < s+4)
    (i.continuous.mono (fun _ h => hs.trans h.1)) (by
      intro t ht
      have hp := hs.trans ht.1.le
      have hr : 0 < lengthAt f t := lt_of_le_of_ne (norm_nonneg _) (hn t ht).1.symm
      have ho := i.orbit hp hr
      exact ⟨(BoundedPair.length_rate (i.law hp) ho).differentiableAt,_,
        BoundedPair.curve_rate i.launch.flight (i.times hp) ho,i.concave hp hr (hn t ht).2⟩)
  rw [add_sub_cancel_left] at hm
  have h : lengthAt f ((s+(s+4))/2) < 9/8 :=
    i.inside _ (by linarith only [hs])
  have ha : 0 ≤ lengthAt f s := norm_nonneg _
  have hb : 0 ≤ lengthAt f (s+4) := norm_nonneg _
  linarith only [ha,hb,h,hm]

theorem collides (hu : u = 0) (hs : 0 ≤ s) : ∃ t ∈ Ioo s (s+4), (f t).2.1 = (f t).2.2 := by
  obtain ⟨t,ht,h⟩ := i.visit hs
  have hx : lengthAt f t = 0 := h.elim id (fun hh => by
    rw [hu,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (hh.not_ge (norm_nonneg _)).elim)
  exact ⟨t,ht,(sub_eq_zero.mp (norm_eq_zero.mp hx)).symm⟩

end Control
end Example

end Tidal.Isosceles

end ThreeBody.Space
