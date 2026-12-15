module

public import ThreeBody.SpatialAxisExpansion

/-! # Locating the closest returns to fourth order in the sideways speed -/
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

def lower (u : ℝ) := u^2/4+3*u^4/64
def upper (u : ℝ) := u^2/4+u^4/12

lemma quartic (hr : 0 < r) (hh : r ≤ 1/4) (hb : 4*r-(13/3)*r^2 ≤ u^2)
    (hu : u^2 ≤ 1/4) : r ≤ upper u := by
  have h₁ : r ≤ (12/35)*u^2 := by
    linarith only [hb,mul_le_mul_of_nonneg_left hh hr.le]
  have h₂ : (127/35)*r ≤ u^2 := by
    have h : r ≤ 3/35 := by linarith only [h₁,hu]
    linarith only [hb,mul_le_mul_of_nonneg_left h hr.le]
  have he := pow_le_pow_left₀ (by positivity) h₂ 2
  unfold upper
  linarith only [hb,he,sq_nonneg r]

namespace Control
variable (i : Control u D f)
include i

lemma cap : u^2 ≤ 1/4 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) i.small 2
  rw [sq_abs] at hh
  linarith only [hh]

theorem at_min (ht : 0 ≤ t) (hr : 0 < lengthAt f t) (hb : lengthAt f t ≤ 1/4)
    (he : IsLocalMin (lengthAt f) t) : lengthAt f t ≤ upper u := by
  have hx := he.hasDerivAt_eq_zero (BoundedPair.length_rate (i.law ht) (i.orbit ht hr))
  have hn : ‖pair (f t)‖ ≠ 0 := hr.ne'
  rw [Early.outward,div_eq_zero_iff] at hx
  have hm := i.spin_formula ht
  rw [hx.resolve_right hn,zero_pow (by decide : 2 ≠ 0),sub_zero] at hm
  have hh := mul_le_mul_of_nonneg_right (i.pair_budget ht hr).1 (sq_nonneg (lengthAt f t))
  rw [sub_mul,show 4/lengthAt f t * lengthAt f t^2 = 4*lengthAt f t by field_simp] at hh
  exact quartic hr hb (by linarith only [hm,hh]) i.cap

theorem pericenter (hs : 0 ≤ s) :
    ∃ t ∈ Ioo s (s+6), IsLocalMin (lengthAt f) t ∧ lengthAt f t ≤ upper u := by
  by_cases hu : u = 0
  · obtain ⟨t,ht,he⟩ := i.collides hu hs
    have hz : lengthAt f t = 0 := by simp [lengthAt,innerRadius,pair,he]
    refine ⟨t,⟨ht.1,by linarith only [ht.2]⟩,?_,by rw [hz];unfold upper;positivity⟩
    exact Filter.Eventually.of_forall (fun y => hz.le.trans (norm_nonneg _))
  obtain ⟨a,ha,ha'⟩ := i.expands hu hs
  obtain ⟨b,hb,hb'⟩ := i.expands hu (by linarith only [hs] : 0 ≤ s+5)
  obtain ⟨x,hx,hx'⟩ := i.visit (by linarith only [hs] : 0 ≤ s+1)
  have hx'' : lengthAt f x < 1/4 :=
    (hx'.resolve_left (i.length_pos hu (by linarith only [hs,hx.1])).ne').trans_le i.cap
  have hm : x ∈ Icc a b := ⟨ha.2.trans hx.1.le,by linarith only [hx.2,hb.1]⟩
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_isMinOn ⟨x,hm⟩
    (i.continuous.mono (fun _ h => (hs.trans ha.1).trans h.1))
  have hl := (he hm).trans_lt hx''
  have hh : a < t := ht.1.lt_of_ne (fun h => hl.not_ge (h ▸ ha'.le))
  have hk : t < b := ht.2.lt_of_ne (fun h => hl.not_ge (h.symm ▸ hb'.le))
  have hp := he.isLocalMin (Icc_mem_nhds hh hk)
  have h₀ := (hs.trans ha.1).trans ht.1
  exact ⟨t,⟨ha.1.trans_lt hh,by linarith only [hk,hb.2]⟩,hp,
    i.at_min h₀ (i.length_pos hu h₀) hl.le hp⟩

end Control
end Example

end Tidal.Isosceles

end ThreeBody.Space
