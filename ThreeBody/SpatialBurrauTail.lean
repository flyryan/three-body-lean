module

public import ThreeBody.SpatialBurrauRates

/-! # Integrable bounds along the outer escape -/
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

variable {p₀ : ℝ → ℝ}

lemma increase (ht : T ≤ t) (hp : ∀ s ∈ Icc T t, ∃ v : ℝ, HasDerivAt p₀ v s ∧ 0 ≤ v) :
    p₀ T ≤ p₀ t := by
  have h : MonotoneOn p₀ (Icc T t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro s hs
      obtain ⟨_,h,_⟩ := hp s hs
      exact h.continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨v,h,_⟩ := hp s (interior_subset hs)
      exact h.differentiableAt.differentiableWithinAt
    intro s hs
    obtain ⟨v,h,hv⟩ := hp s (interior_subset hs)
    rwa [h.deriv]
  exact h (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- A lower bound with an integrable tail, valid at every finite time. -/
lemma lower (ht : T ≤ t) (hc : 0 ≤ c)
    (hp : ∀ s ∈ Icc T t, ∃ v : ℝ, HasDerivAt p₀ v s ∧ -(c/(28+(s-T))^2) ≤ v) :
    p₀ T - c/28 ≤ p₀ t := by
  have H : p₀ T-c/(28+(T-T)) ≤ p₀ t-c/(28+(t-T)) := by
    apply increase (p₀ := fun s => p₀ s-c/(28+(s-T))) ht
    intro s hs
    obtain ⟨v,h,hv⟩ := hp s hs
    have hd : 0 < 28+(s-T) := by linarith [hs.1]
    have hg : HasDerivAt (fun u => 28+(u-T)) 1 s :=
      ((hasDerivAt_id' s).sub_const T).const_add _
    refine ⟨_,h.sub ((hasDerivAt_const s c).div hg hd.ne'),?_⟩
    simpa only [zero_mul,mul_one,zero_sub,neg_div,sub_nonneg] using hv
  rw [sub_self,add_zero] at H
  exact H.trans (sub_le_self _ (by have := sub_nonneg.mpr ht; positivity))

lemma travel (ht : T ≤ t)
    (hp : ∀ s ∈ Icc T t, ∃ v : ℝ, HasDerivAt p₀ v s ∧ 3/2 ≤ v) :
    p₀ T + 3/2*(t-T) ≤ p₀ t := by
  have H : p₀ T-3/2*T ≤ p₀ t-3/2*t := by
    apply increase (p₀ := fun s => p₀ s-3/2*s) ht
    intro s hs
    obtain ⟨v,h,hv⟩ := hp s hs
    refine ⟨_,h.sub ((hasDerivAt_id' s).const_mul (3/2)),?_⟩
    rwa [mul_one,sub_nonneg]
  linarith only [H]

end Burrau

end ThreeBody.Space
