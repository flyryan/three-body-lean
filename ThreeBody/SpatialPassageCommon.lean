module

public import ThreeBody.SpatialPassageSpike

/-! # Velocity spikes common to all three interbody vectors -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
lemma offset_lag {k K : ℝ} (hk : k ≠ 0) (hx : ‖x‖ < r)
    (hy : (K+r)/|k| < ‖y‖) : K < ‖x+k • y‖ := by
  have he := (div_lt_iff₀ (abs_pos.mpr hk)).mp hy
  have hm := (abs_le.mp (compare_norm x y k)).1
  linarith only [hx,he,hm]

theorem common_spike (g : Clock M f)
    (hy : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) (T K : ℝ) :
    ∃ t > T, Sundman.ordinary (f t) ∧ ∀ i, K < rate f i t := by
  let b := ‖W‖+1
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hy.norm.eventually (gt_mem_nhds (lt_add_one ‖W‖)))
  obtain ⟨t,ht,hs,ho,hk⟩ := spike g (max T S)
    (max K (max ((K+b)/|right M|) ((K+b)/|-left M|)))
  obtain ⟨hT,h₁⟩ := max_lt_iff.mp ht
  obtain ⟨h₂,h₃,h₄⟩ := (max_lt_iff.mp hk).imp_right max_lt_iff.mp
  have hv := ((g.physical hs).regular ho).2.1.hasDerivAt
  have hu : ‖Flyout.offset M (deriv f t)‖ < b := by
    rw [← (Flyout.offset_deriv M hv).deriv]
    exact hS t h₁.le
  refine ⟨t,hT,ho,fun i => ?_⟩
  rw [rate,(derivative i hv).deriv]
  cases i
  · exact h₂
  · rw [show vector .AB (deriv f t) = _ from Flyout.first M (deriv f t)]
    exact offset_lag (Flyout.right_pos M).ne' hu h₃
  rw [show vector .AC (deriv f t) = _ from Flyout.second M (deriv f t)]
  exact offset_lag (neg_ne_zero.mpr (Flyout.left_pos M).ne') hu h₄

theorem singular_speeds (H : MaximalFlight M Q V D f) (h : Outcome D f)
    (hs : ¬ Detection.Hyperbolic M D f) :
    (∀ T K, ∃ t > T, Sundman.ordinary (f t) ∧ ∀ i, K < rate f i t) ∧
    (∀ i, ¬ speedLimit f i) := by
  have he := Ejection.journey H
  obtain ⟨g,W,_,_,hy,_⟩ := RadialPhase.make_clock he h ((h.singular_iff he).mp hs).1
  refine ⟨common_spike g hy,?_⟩
  rintro i ⟨c,hc⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hc.eventually (gt_mem_nhds (lt_add_one c)))
  obtain ⟨t,ht,_,hr⟩ := common_spike g hy T (c+1)
  exact (hr i).not_ge (hT t ht.le).le

end Tidal.Passage

end ThreeBody.Space
