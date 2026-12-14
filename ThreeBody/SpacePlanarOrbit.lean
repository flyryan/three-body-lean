module

public import ThreeBody.SpacePlanarLaw

/-! # The all-time, unregularized planar Pythagorean problem. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau.Planar

open Seven (initial masses)
variable {D : Set ℝ} {Q V : Triple3} {F : ℝ → Triple3} {s t : ℝ}

lemma travel (h : Permanent initial 0 F) (t : ℝ) (ht : 72 ≤ |t|) :
    1/648 < radius (drop F t) ∧ radius (drop F t) < 2 ∧
    32+3/2*(|t|-72) ≤ distance (drop F t) := by
  rw [rad_eq,dist_eq,recover h]
  exact h.distances t ht

lemma future (h : Permanent initial 0 F) :
    Tendsto (fun t => distance (drop F t)) atTop atTop := by
  simp only [dist_eq,recover h]
  exact h.leaves

lemma past (h : Permanent initial 0 F) :
    Tendsto (fun t => distance (drop F t)) atBot atTop := by
  have hh := (future h).comp (tendsto_neg_atBot_atTop (G:=ℝ))
  simpa only [Function.comp_def,even h] using! hh

/-- The entire conclusion lives in the physical plane. A competing
solution may be defined only on its own open interval about time zero. -/
theorem orbit (H : ∃! F : ℝ → Triple3, Permanent initial 0 F) :
    ∃! g : ℝ → State,
      Newtonian g univ ∧
      (∀ t, g (-t) = g t) ∧
      (∀ t, 1/2500 ≤ ‖(g t).2.1-(g t).1‖ ∧ 1/2500 ≤ ‖(g t).2.2-(g t).2.1‖ ∧
        1/2500 ≤ ‖(g t).2.2-(g t).1‖) ∧
      (∃ K : ℝ, ∀ t, ‖(g t).2.2-(g t).2.1‖ ≤ K) ∧
      Tendsto (fun t => ‖(g t).1-(1/9:ℝ) • ((4:ℝ) • (g t).2.1+(5:ℝ) • (g t).2.2)‖)
        atTop atTop ∧
      Tendsto (fun t => distance (g t)) atBot atTop ∧
      (∀ t : ℝ, 72 ≤ |t| → 1/648 < radius (g t) ∧ radius (g t) < 2 ∧
        32+3/2*(|t|-72) ≤ distance (g t)) ∧
      ∀ (D : Set ℝ) (w : ℝ → State), IsOpen D → IsPreconnected D → 0 ∈ D →
        Newtonian w D → EqOn w g D := by
  obtain ⟨F,h,_⟩ := H
  refine ⟨drop F,⟨(newton_iff _).mpr (motion h),even h,separation h,?_,future h,past h,
    travel h,fun _ _ ho hc hz hw => agrees h ho hc hz ((newton_iff _).mp hw)⟩,?_⟩
  · obtain ⟨K,hK⟩ := h.bound
    refine ⟨K,fun t => ?_⟩
    change radius (drop F t) ≤ K
    rw [rad_eq,recover h]
    exact hK t
  intro w hw
  exact funext fun t => agrees h isOpen_univ isPreconnected_univ (mem_univ _)
    ((newton_iff _).mp hw.1) (mem_univ t)

end Burrau.Planar

end ThreeBody.Space
