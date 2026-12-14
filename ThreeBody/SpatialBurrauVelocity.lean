module

public import ThreeBody.SpatialBurrauDisplacement

/-! # A positive limiting relative velocity -/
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

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {m : ℝ → X} {g₀ : ℝ → ℝ}

theorem remaining (hg : Tendsto g₀ atTop (𝓝 0))
    (h : ∀ a ≥ T, 0 ≤ g₀ a ∧
      ∃ b d, HasDerivAt m b a ∧ HasDerivAt g₀ d a ∧ ‖b‖ ≤ -d) :
    ∃ V : X, Tendsto m atTop (𝓝 V) ∧ ∀ t ≥ T, ‖V-m t‖ ≤ g₀ t := by
  apply limit_control hg
  intro s t hs hst
  exact (displacement hst (fun a ha => (h a (hs.trans ha.1)).2)).trans
    (sub_le_self _ (h t (hs.trans hst)).1)

lemma horizon_clock (T : ℝ) : Tendsto (fun t => 28+(t-T)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b+T)] with t ht
  linarith

lemma inverse_tail (ha : T ≤ a) :
    HasDerivAt (fun u => 12/(28+(u-T))) (-(12/(28+(a-T))^2)) a := by
  have hd : 0 < 28+(a-T) := by linarith
  have hg : HasDerivAt (fun u => 28+(u-T)) 1 a :=
    ((hasDerivAt_id' a).sub_const T).const_add _
  simpa only [zero_mul,zero_sub,mul_one,neg_div] using!
    (hasDerivAt_const a (12:ℝ)).div hg hd.ne'

/-- A single outgoing relative velocity and an explicit error at every later time. -/
theorem Launch.velocity_limit (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    ∃ U : E, 11/7 ≤ ‖U‖ ∧ Tendsto (fun t => away (deriv f t)) atTop (𝓝 U) ∧
      ∀ t ≥ T, ‖U - away (deriv f t)‖ ≤ 12/(28+(t-T)) := by
  obtain ⟨U,hu,hb⟩ := remaining (T:=T) (m:=fun t => away (deriv f t))
    ((horizon_clock T).const_div_atTop 12) (by
      intro a ha
      have z := h.continue (h.forever H ha) ha
      have h₀ := sub_nonneg.mpr ha
      have hx := right_mem_Icc.mpr ha
      refine ⟨by positivity,_,_,away_deriv (z.force a hx),inverse_tail ha,?_⟩
      rw [neg_neg]
      exact (z.region a hx).outer_force h₀)
  refine ⟨U,?_,hu,hb⟩
  obtain ⟨W,hw,_,h'⟩ := forward_unit h.departure
  have hv := (h'.trans (le_abs_self _)).trans (projected hw _)
  have hh := hb T le_rfl
  rw [sub_self,add_zero,norm_sub_rev] at hh
  linarith only [hv,hh,norm_sub_norm_le (away (deriv f T)) U]

end Burrau

end ThreeBody.Space
