module

public import ThreeBody.SpatialAxisVisits

/-! # A short pair must expand again within a unit of time -/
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

lemma length_pos (hu : u ≠ 0) (ht : 0 ≤ t) : 0 < lengthAt f t :=
  norm_pos_iff.mpr ((ordinary_edges _).mp (i.safe hu (i.times ht))).2.1

lemma dilation_small (ht : 0 ≤ t) (hr : 0 < lengthAt f t) (hb : lengthAt f t ≤ 1/4) :
    |Detection.dilation f t| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,Detection.dilation]
  have hh := mul_le_mul_of_nonneg_right (i.pair_budget ht hr).2 (sq_nonneg (lengthAt f t))
  rw [sub_mul,show 4/lengthAt f t * lengthAt f t^2 = 4*lengthAt f t by field_simp] at hh
  linarith only [i.spin_formula ht,hh,sq_nonneg u,hb,sq_nonneg (lengthAt f t)]

lemma tide_small (ht : 0 ≤ t) (hb : lengthAt f t ≤ 1/4) :
    -(1/16) ≤ Detection.effect system f t := by
  have hd : 1 ≤ ‖(f t).2.2-(f t).1‖ :=
    (show 1 ≤ separation (f t) by linarith only [i.far ht,ht]).trans (min_le_right _ _)
  have hv := pow_le_pow_left₀ zero_le_one hd 3
  rw [one_pow] at hv
  have hl := pow_le_pow_left₀ (show 0 ≤ lengthAt f t from norm_nonneg _) hb 2
  have hm := mul_le_mul (inv_le_one_of_one_le₀ hv) hl (sq_nonneg _) zero_le_one
  rw [Detection.effect,equal_force (i.symmetric ht),real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  change -(1/16) ≤ -((1:ℝ)*1*(‖(f t).2.2-(f t).1‖^3)⁻¹)*lengthAt f t ^ 2
  linarith only [hm]

lemma dilation_grows (ht : 0 ≤ t) (hr : 0 < lengthAt f t) (hb : lengthAt f t ≤ 1/4) :
    ∃ c : ℝ, HasDerivAt (Detection.dilation f) c t ∧ 3 ≤ c := by
  obtain ⟨_,hv,ha⟩ := (i.law ht).regular (i.orbit ht hr)
  refine ⟨_,Detection.virial hv.hasDerivAt ha hr,?_⟩
  have hl := div_le_div_of_nonneg_left two_pos.le hr hb
  rw [specific,masses.1]
  change 3 ≤ 2*(‖pair (deriv f t)‖^2/2-2/lengthAt f t) + 2/lengthAt f t +
    Detection.effect system f t
  have he := (i.pair_budget ht hr).1
  rw [show (4:ℝ)/lengthAt f t = 2*(2/lengthAt f t) by ring] at he
  linarith only [hl,he,i.tide_small ht hb]

/-- A noncolliding pair cannot remain in the small region for one
full unit of time. -/
theorem expands (hu : u ≠ 0) (hs : 0 ≤ s) :
    ∃ t ∈ Icc s (s+1), 1/4 < lengthAt f t := by
  by_contra! hn
  have he := increase (p₀:=fun t => Detection.dilation f t - 3*t)
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 from zero_le_one) : s ≤ s+1) fun t ht => by
    have hp := hs.trans ht.1
    obtain ⟨c,hc,hc'⟩ := i.dilation_grows hp (i.length_pos hu hp) (hn t ht)
    exact ⟨_,hc.sub ((hasDerivAt_id' t).const_mul 3),by linarith only [hc']⟩
  have ha := i.dilation_small hs (i.length_pos hu hs) (hn s (left_mem_Icc.mpr (by linarith)))
  have ht : 0 ≤ s+1 := by linarith only [hs]
  have hb := i.dilation_small ht (i.length_pos hu ht) (hn (s+1) (right_mem_Icc.mpr (by linarith)))
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,he]

end Control
end Example

end Tidal.Isosceles

end ThreeBody.Space
