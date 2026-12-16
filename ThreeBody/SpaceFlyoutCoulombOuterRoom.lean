module

public import ThreeBody.SpaceFlyoutCoulombOuterScale

/-! # Uniform bounds on the exterior scale at late times -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
lemma linear_scale (j : Echo.Apart M e D f W) (hi : Outcome D f) :
    ∃ b > 0, ∀ᶠ t in atTop,
      t^2 ≤ b*rho M f t^3 ∧ t*‖deriv (jacobi M f) t‖ ≤ b*rho M f t := by
  obtain ⟨T,c,hc,_,ht⟩ := hi.1
  obtain ⟨b,_,hb⟩ := j.small
  have hp : 0 < 2/c := by positivity
  refine ⟨max ((2/c)^2) (2/c*(‖W‖+1)),
    (sq_pos_of_pos hp).trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ),
    (outside j).eventually (eventually_ge_atTop (max b 1)), hb,
    j.speed.norm.eventually (gt_mem_nhds (show ‖W‖ < ‖W‖+1 by linarith))] with t ht' hs hr hu hv
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  have hl : 0 < rho M f t := zero_lt_one.trans_le h₂
  have h₃ : t ≤ 2/c*rho M f t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    change innerRadius (f t) ≤ b at hu
    change b ≤ outerRadius M (f t) at h₁
    change t*c ≤ 2*outerRadius M (f t)
    linarith only [hu,ht _ ht',h₁,(abs_le.mp (Ejection.near_pair M (f t))).2]
  constructor
  · have hi := pow_le_pow_left₀ hs h₃ 2
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h₂ (by decide))
      (sq_nonneg _) ((sq_pos_of_pos hp).le.trans (le_max_left _ _)))
  · have hi := mul_le_mul h₃ hv.le (norm_nonneg _) (by positivity)
    rw [mul_right_comm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le)

lemma of_outcome (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D) (hi : Outcome D f) :
    ∃ W, 0 < ‖W‖ ∧ Ray M (M.energyOf Q V) D f W := by
  obtain ⟨W,_,hv,_,hw,he⟩ := hi.limits (Ejection.journey H)
  have hg := Echo.of_outcome H.flight hd hi hv
  exact ⟨W,hw,hg,he,linear_scale hg hi⟩

def gap (M : Masses) (f : ℝ → Triple3) (t : ℝ) := rho M f t/2

structure Room (M : Masses) (f : ℝ → Triple3) (b t : ℝ) : Prop where
  time : 0 < t
  pos : 0 < gap M f t
  limited : lengthAt f t ≤ b
  away : lengthAt f t ≤ gap M f t
  square : t^2 ≤ 8*b*gap M f t^3
  product : t*‖deriv (jacobi M f) t‖ ≤ 2*b*gap M f t

lemma Ray.room (j : Ray M e D f W) :
    ∃ b > 0, ∀ᶠ t in atTop, Room M f b t := by
  obtain ⟨a,ha,ht⟩ := j.generous
  obtain ⟨b,hb,hl⟩ := j.small
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),ht,hl,
    (outside j.toApart).eventually (eventually_ge_atTop (2*b))] with t hp ht hl hr
  have hg : 0 < rho M f t := (mul_pos two_pos hb).trans_le hr
  refine ⟨hp,by unfold gap; positivity,hl.trans (le_max_right _ _),?_,?_,?_⟩
  · unfold gap;linarith
  · exact ht.1.trans ((mul_le_mul_of_nonneg_right (le_max_left a b)
      (pow_pos hg 3).le).trans (by unfold gap;exact le_of_eq (by ring)))
  · exact ht.2.trans ((mul_le_mul_of_nonneg_right (le_max_left a b)
      hg.le).trans (by unfold gap;exact le_of_eq (by ring)))

lemma Room.clear (g : Room M f b t) : gap M f t ≤ separation (f t) := by
  have hl : innerRadius (f t) ≤ outerRadius M (f t)/2 := g.away
  change outerRadius M (f t)/2 ≤ _
  linarith only [hl,(abs_le.mp (Ejection.near_pair M (f t))).1]

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
