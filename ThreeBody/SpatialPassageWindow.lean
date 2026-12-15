module

public import ThreeBody.SpatialPassageBands

/-! # Simultaneous low and high speeds in each sufficiently late period -/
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
def model (M : Masses) (W y : E) : Side → ℝ
  | .BC => ‖y‖
  | .AB => ‖W + right M • y‖
  | .AC => ‖W + (-left M) • y‖

lemma all_sides {p : ℝ → Side → Prop} (h : ∀ i, ∀ᶠ t in atTop, p t i) :
    ∀ᶠ t in atTop, ∀ i, p t i := by
  filter_upwards [h .BC,h .AB,h .AC] with t hu hv hw i
  cases i
  · exact hu
  · exact hv
  exact hw

variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

theorem asymptotic (i : Side) :
    Tendsto (fun t => rate f i t - model M W (Y t) i) atTop (𝓝 0) := by
  cases i
  · have hv := g.velocity.norm
    rw [norm_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [g.active] with t ht
    rw [rate,(derivative .BC ht).deriv,Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  · exact translate g (right M) .AB (Flyout.first M)
  exact translate g (-left M) .AC (Flyout.second M)

lemma less (ht : ∀ i, model M W (Y t) i < l) :
    ∀ᶠ u in atTop, ∃ s ∈ Icc u (u+T), ∀ i, rate f i s < l := by
  have he : ∀ᶠ s in atTop, ∀ i, rate f i s - model M W (Y s) i <
      l - model M W (Y t) i :=
    all_sides fun i => (asymptotic g i).eventually (gt_mem_nhds (sub_pos.mpr (ht i)))
  obtain ⟨S,hS⟩ := eventually_atTop.mp he
  have hp : Function.Periodic Y T := fun u => (g.law.cycle u).2
  filter_upwards [eventually_ge_atTop S] with u hu
  obtain ⟨s,hs,hv⟩ := hp.exists_mem_Ico g.law.duration t u
  refine ⟨s,⟨hs.1,hs.2.le⟩,fun i => ?_⟩
  have hw := hS s (hu.trans hs.1) i
  rw [hv] at hw
  exact (sub_lt_sub_iff_right _).mp hw

lemma greater (ht : ∀ i, h < model M W (Y t) i) :
    ∀ᶠ u in atTop, ∃ s ∈ Icc u (u+T), ∀ i, h < rate f i s := by
  have he : ∀ᶠ s in atTop, ∀ i, h - model M W (Y t) i <
      rate f i s - model M W (Y s) i :=
    all_sides fun i => (asymptotic g i).eventually (lt_mem_nhds (sub_neg.mpr (ht i)))
  obtain ⟨S,hS⟩ := eventually_atTop.mp he
  have hp : Function.Periodic Y T := fun u => (g.law.cycle u).2
  filter_upwards [eventually_ge_atTop S] with u hu
  obtain ⟨s,hs,hv⟩ := hp.exists_mem_Ico g.law.duration t u
  refine ⟨s,⟨hs.1,hs.2.le⟩,fun i => ?_⟩
  have hw := hS s (hu.trans hs.1) i
  rw [hv] at hw
  exact (sub_lt_sub_iff_right _).mp hw

end Tidal.Passage

end ThreeBody.Space
