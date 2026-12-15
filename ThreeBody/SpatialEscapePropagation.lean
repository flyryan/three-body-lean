module

public import ThreeBody.SpatialEscapeDuring

/-! # A single continuous margin prevents either bound from failing -/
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

namespace Certificate
variable (c₀ : Certificate M e L f T)
include c₀

lemma improve (H : Flight M e D f)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) (hz : ∀ s ∈ Icc T t, Band M L (f s)) :
    innerRadius (f t) < L ∧ rho M f T ≤ rho M f t := by
  obtain ⟨v,hv,hr⟩ := c₀.speed
  have ha := c₀.advance H hv hr.le ht hd hz
  have hs := (c₀.during H hv hr.le ht hd hz).2
  refine ⟨(hz _ (right_mem_Icc.mpr ht)).cannot_reach (H.laws _ (hd (right_mem_Icc.mpr ht)))
    c₀.length ?_,(le_add_of_nonneg_right (mul_nonneg hv.le (sub_nonneg.mpr ht))).trans ha⟩
  exact (Test.binding c₀).trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (outer_pos M).le) two_pos.le)

lemma secure (H : Flight M e D f) (ht : T ≤ t) (hd : Icc T t ⊆ D) :
    Band M L (f t) := by
  let m := (heavy M*L + rho M f T)/2
  have hm : heavy M*L < m := by unfold m;linarith only [Test.outside c₀]
  have hm' : m < rho M f T := by unfold m;linarith only [Test.outside c₀]
  let gap := fun s => min (L-innerRadius (f s)) (rho M f s-m)
  have band (s : ℝ) (hs : 0 ≤ gap s) : Band M L (f s) := by
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
    exact ⟨sub_nonneg.mp h₁,hm.trans_le (sub_nonneg.mp h₂)⟩
  apply band
  apply le_of_lt
  apply Bounds.Arc.strict_prefix (q:=gap) ht
    (le_min (sub_nonneg.mpr (Test.inside c₀).le) (sub_nonneg.mpr hm'.le))
  · intro s hs
    have hc := (H.laws _ (hd hs)).cont
    exact (continuousAt_const.sub (pair_cont.norm.continuousAt.comp hc)).min
      (((Flyout.offset_cont M).norm.continuousAt.comp hc).sub continuousAt_const)
  intro s hs h
  have ha : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
  obtain ⟨hi,hr⟩ := c₀.improve H hs.1 (ha.trans hd) (fun u hu => band u (h _ hu))
  exact lt_min (sub_pos.mpr hi) (sub_pos.mpr (hm'.trans_le hr))

theorem forward (H : Flight M e D f) (hT : T ∈ D) (ht : t ∈ D) (htt : T ≤ t)
    (hv : 0 < v) (hr : v^2 ≤ score M L f T) :
    innerRadius (f t) < L ∧ rho M f T + v*(t-T) ≤ rho M f t ∧
      v < radialSpeed M f t ∧ score M L f T ≤ score M L f t := by
  have hd := H.interval.Icc_subset hT ht
  have hz (s : ℝ) (hs : s ∈ Icc T t) := c₀.secure H hs.1 ((Icc_subset_Icc_right hs.2).trans hd)
  exact ⟨(c₀.improve H htt hd hz).1,c₀.advance H hv hr htt hd hz,c₀.during H hv hr htt hd hz⟩

end Certificate

end Tidal.Endpoint

end ThreeBody.Space
