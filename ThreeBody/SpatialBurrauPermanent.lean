module

public import ThreeBody.SpatialBurrauEnergyLimit

/-! # A single physical statement with speed, position, energy and spin bounds -/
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

/-- Quantitative conclusions in the original Newtonian variables. -/
structure Permanent (Q V : Triple3) (F : ℝ → Triple3) : Prop where
  newton : Moving Q V univ F
  unique : ∀ {D : Set ℝ} {G : ℝ → Triple3},
    IsOpen D → IsPreconnected D → 0 ∈ D → Moving Q V D G → EqOn G F D
  clearance : ∀ t, Newton.Apart (F t) (1/2500)
  bound : ∃ K : ℝ, ∀ t, ‖pair (F t)‖ ≤ K
  distances : ∀ t : ℝ, 72 ≤ |t| →
    1/648 < ‖pair (F t)‖ ∧ ‖pair (F t)‖ < 2 ∧
    32+3/2*(|t|-72) ≤ ‖away (F t)‖
  leaves : Tendsto (fun t => ‖away (F t)‖) atTop atTop
  separates : Tendsto (fun t => ‖(F t).2.1-(F t).1‖) atTop atTop ∧
    Tendsto (fun t => ‖(F t).2.2-(F t).1‖) atTop atTop
  outgoing : ∃ U : E, 11/7 ≤ ‖U‖ ∧ Tendsto (fun t => away (deriv F t)) atTop (𝓝 U) ∧
    (∀ t ≥ 72, ‖U-away (deriv F t)‖ ≤ 12/(28+(t-72))) ∧
    (∀ t ≥ 72, ‖away (F t)-away (F 72)-(t-72) • U‖ ≤ 12*log (1+(t-72)/28)) ∧
    masses.energyOf Q V - 9/8*‖U‖^2 < -14 ∧
    Tendsto (fun t => binaryEnergy (F t) (deriv F t)) atTop
      (𝓝 (masses.energyOf Q V - 9/8*‖U‖^2))
  momentum : ∃ J : ℝ, 1/5 ≤ |J| ∧ Tendsto (fun t => turn (F t) (deriv F t)) atTop (𝓝 J) ∧
    ∀ t ≥ 72, |J - turn (F t) (deriv F t)| ≤ 24/(28+(t-72))^2

theorem Reaches.permanent (ha : Reaches Q V) (hb : Reaches Q (-V))
    (hq : Sundman.ordinary Q) (he : masses.energyOf Q V ≤ -12) :
    ∃! F : ℝ → Triple3, Permanent Q V F := by
  obtain ⟨D,F,H⟩ := spatial masses Q V hq
  have hd : D = univ := eq_univ_of_forall fun t => (ha.both hb hq he H t).1
  subst D
  have hh := ha.both hb hq he H
  have hc (t : ℝ) := (hh t).2.1
  have hm := regular_motion H hc
  have hl := ha.launch he H
  refine ⟨F,⟨hm,fun ho hp hz hg => hm.agree hc ho hp hz hg,hc,?_,
    fun t => (hh t).2.2,(hl.escape H).limit,hl.outer_limits H,?_,hl.spin_limit H⟩,?_⟩
  · have h : ContinuousOn (fun t => pair (F t)) (Icc (-72:ℝ) 72) :=
      fun t _ => (pair_cont.continuousAt.comp
        (hm.2.2 t (mem_univ _)).1.continuousAt).continuousWithinAt
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h
    refine ⟨max B 2,fun t => ?_⟩
    rcases le_total |t| 72 with h|h
    · exact (hB t (abs_le.mp h)).trans (le_max_left _ _)
    exact ((hh t).2.2 h).2.1.le.trans (le_max_right _ _)
  · obtain ⟨U,hu,hv,hb⟩ := hl.velocity_limit H
    refine ⟨U,hu,hv,hb,fun t ht => hl.track H hb ht,?_,hl.energy_limit H hv⟩
    linarith only [he,pow_le_pow_left₀ (by norm_num) hu 2]
  intro G hG
  exact funext fun t => hm.agree hc isOpen_univ isPreconnected_univ (mem_univ _)
    hG.newton (mem_univ t)

end Burrau

end ThreeBody.Space
