module

public import ThreeBody.SpatialEscapeMarginal

/-! # One quartic root for each choice of masses -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

/-- A polynomial of degree at most four, independent of the observed
energy, speed and distance. -/
def polynomial (M : Masses) (x : ℝ) :=
  scale M*x^2*(light M*heavy M) * ((1+light M*x)^2-(1-heavy M*x)^2) -
    pairProduct M*(1-heavy M*x)^2*(1+light M*x)^2

lemma root_iff (hx : 0 < s) (hn : heavy M*s < 1) :
    polynomial M s = 0 ↔ marginal M 1 s = pairProduct M := by
  obtain ⟨h₁,h₂,_⟩ := point_pos (light_pos M) (heavy_pos M) hx.le hn
  have hh := mul_ne_zero (pow_ne_zero 2 h₁.ne') (pow_ne_zero 2 h₂.ne')
  have hi : polynomial M s = (marginal M 1 s-pairProduct M)*
      ((1-heavy M*s)^2*(1+light M*s)^2) := by
    have eq : (1/(1-heavy M*s)^2-1/(1+light M*s)^2)*
        ((1-heavy M*s)^2*(1+light M*s)^2) =
        (1+light M*s)^2-(1-heavy M*s)^2 := by
      rw [sub_mul,←mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero 2 h₁.ne'),one_mul,
        mul_comm ((1-heavy M*s)^2) ((1+light M*s)^2),←mul_assoc,
        one_div,inv_mul_cancel₀ (pow_ne_zero 2 h₂.ne'),one_mul]
    unfold polynomial marginal stretch
    rw [←eq]
    ring
  rw [hi,mul_eq_zero,or_iff_left hh,sub_eq_zero]

theorem root_exists (M : Masses) :
    ∃ s : ℝ, 0 < s ∧ heavy M*s < 1 ∧ polynomial M s = 0 := by
  have hb := heavy_pos M
  have ha := light_pos M
  have hc := scale_pos M
  have hd := pair_pos M
  have hl : polynomial M 0 < 0 := by simpa [polynomial] using hd
  have hr : 0 < polynomial M (1/heavy M) := by
    unfold polynomial
    rw [mul_one_div_cancel hb.ne',sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,sub_zero]
    positivity
  have hc' : Continuous (polynomial M) := by unfold polynomial; fun_prop
  obtain ⟨x,⟨hx,hy⟩,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/heavy M by positivity)
    hc'.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  refine ⟨x,hx.lt_of_ne ?_,(lt_div_iff₀' hb).mp (hy.lt_of_ne ?_),he⟩
  · rintro rfl
    exact hl.ne he
  rintro rfl
  exact hr.ne' he

theorem unique_root (M : Masses) :
    ∃! s : ℝ, 0 < s ∧ heavy M*s < 1 ∧ polynomial M s = 0 := by
  obtain ⟨s,hs,hn,hp⟩ := root_exists M
  refine ⟨s,⟨hs,hn,hp⟩,?_⟩
  rintro t ⟨ht,hm,hq⟩
  have he := ((root_iff ht hm).mp hq).trans ((root_iff hs hn).mp hp).symm
  rcases lt_trichotomy t s with h|h|h
  · exact ((marginal_lt ht h hn).ne he).elim
  · exact h
  exact ((marginal_lt hs h hm).ne he.symm).elim

end Tidal.Endpoint

end ThreeBody.Space
