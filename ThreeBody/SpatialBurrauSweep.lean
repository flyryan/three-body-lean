module

public import ThreeBody.SpatialBurrauRayRates

/-! # Every horizontal direction recurs in uniformly bounded physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

lemma Launch.fixed_sign (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      ∀ t ≥ T, 1/6 ≤ c*(-turn (f t) (deriv f t)) := by
  have hi := h.departure.rotation
  rcases le_total 0 (turn (f T) (deriv f T)) with hc|hc
  · rw [abs_of_nonneg hc] at hi
    refine ⟨-1,Or.inr rfl,fun t ht => ?_⟩
    have ha := (h.continue (h.forever H ht) ht).change
    linarith only [hi,(abs_le.mp ha).1]
  rw [abs_of_nonpos hc] at hi
  refine ⟨1,Or.inl rfl,fun t ht => ?_⟩
  have ha := (h.continue (h.forever H ht) ht).change
  linarith only [hi,(abs_le.mp ha).2]

lemma rate_lower (hk : 0 < horiz x x) (hx : ‖x‖ < 2) (hy : 1/6 ≤ c*(-det x y)) :
    1/48 ≤ c * (-det x y/(2*horiz x x)) := by
  have hl : horiz x x ≤ ‖x‖^2 := by
    rw [norm3]
    unfold horiz
    nlinarith only [sq_nonneg (x 2)]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [hy,hl,hx,norm_nonneg x]

/-- Starting at any time after escape is certified, every horizontal
bearing occurs in the next 151 units of physical time. -/
theorem Launch.sweep (h : Launch f D T) (H : MaximalFlight masses Q V D f)
    (hs : T ≤ s) (hk : 0 < horiz L L) :
    ∃ t ∈ Icc s (s+151), det L (pair (f t)) = 0 ∧ 0 < horiz L (pair (f t)) := by
  by_contra hn
  obtain ⟨c,hc,hg⟩ := h.fixed_sign H
  let p₀ := fun u => phaseGap (horiz L (pair (f u))) (det L (pair (f u)))
  apply window_branch (p₀:=p₀) (s:=s) hc
  · intro t
    exact ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
  intro t ht
  have he := hs.trans ht.1
  have hh := h.continue (h.forever H he) he
  have hr := horiz_pos (cross_xy hh.rotation)
  have hv := pair_deriv (hh.velocity t (right_mem_Icc.mpr he))
  exact ⟨_,window_rate hv hk hr (fun w => hn ⟨t,ht,w⟩),
    rate_lower hr hh.inside.2 (hg t he)⟩

end Burrau

end ThreeBody.Space
