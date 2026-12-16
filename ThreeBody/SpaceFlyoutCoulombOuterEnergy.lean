module

public import ThreeBody.SpaceFlyoutCoulombOuterRemainder

/-! # Pair energy tracks a constant to second order in inverse time -/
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
open Flyout (left right left_pos right_pos)
open Scattering (remValue remForce)
open RadialPhase (edge_small surplus residual potential_split)
open Newton.Transport (near_remainder)

def level (M : Masses) (e : ℝ) (W : E) :=
  (e - outerMass M * ‖W‖^2/2)/innerMass M

namespace Ray
variable (j : Ray M e D f W)
include j

lemma level_neg : level M e W < 0 := by
  have hh := j.bound
  unfold Echo.leading at hh
  exact div_neg_of_neg_of_pos (by linarith only [hh]) (inner_pos M)

lemma potential (ha : |a| ≤ 1) :
    Decay 2 (fun t => remValue M (f t) a) := by
  obtain ⟨b,hb,hh⟩ := j.room
  exact ⟨8*b^3,by positivity,hh.mono fun _ ht => ht.value_decay ha⟩

lemma work (ha : |a| ≤ 1) :
    Decay 3 (fun t => ⟪deriv (jacobi M f) t,remForce M (f t) a⟫) := by
  obtain ⟨b,hb,hh⟩ := j.room
  exact ⟨48*b^4,by positivity,hh.mono fun _ ht => ht.velocity_decay ha⟩

lemma monopole : Decay 2 (fun t => surplus M (f t)) := by
  simp only [potential_split]
  exact ((j.potential (by rw [abs_neg,abs_of_pos (right_pos M)]; exact Detection.right_unit M)).const_mul _).add ((j.potential (by
      rw [abs_of_pos (left_pos M)]; exact Detection.left_unit M)).const_mul _)

lemma gradient : Decay 3 (fun t => ⟪deriv (jacobi M f) t,RadialPhase.residual M (f t)⟫) := by
  simp only [RadialPhase.residual,inner_add_right,real_inner_smul_right]
  exact ((j.work (by rw [abs_neg,abs_of_pos (right_pos M)]; exact Detection.right_unit M)).const_mul _).add ((j.work (by
      rw [abs_of_pos (left_pos M)]; exact Detection.left_unit M)).const_mul _)

lemma adjustment : Tracks 2 (instant M e f) (central M e f) := by
  apply (j.monopole.const_mul (outerMass M * Detection.gravity M/innerMass M)).eq
  filter_upwards with t
  unfold instant central surplus Detection.outerRadius Ejection.jacobi
  ring

lemma central_limit : Tendsto (central M e f) atTop (𝓝 (level M e W)) := by
  have hq : Tendsto (fun t => ‖jacobi M f t‖⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, rho, jacobi] using
      (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (outside j.toApart)
  have hi := ((((hq.const_mul (Detection.gravity M)).sub
    ((j.speed.norm.pow 2).div_const 2)).const_mul (outerMass M)).const_add e).div_const (innerMass M)
  rw [show (e + outerMass M*(Detection.gravity M*0-‖W‖^2/2))/innerMass M =
    level M e W by unfold level; ring] at hi
  exact hi

theorem energy : Tracks 2 (instant M e f) (fun _ => level M e W) := by
  have hh := (outside j.toApart).eventually (eventually_gt_atTop (0:ℝ))
  obtain ⟨a,hl,ha⟩ := integrate (n:=2) (by decide) (F:=central M e f)
    (G:=fun t => -(outerMass M * Detection.gravity M/innerMass M) *
      ⟪deriv (jacobi M f) t,RadialPhase.residual M (f t)⟫)
    ((j.live.and hh).mono fun _ ht => RadialPhase.central_rate j.flow ht.1.1 ht.1.2 ht.2)
    (j.gradient.const_mul _)
  rw [tendsto_nhds_unique hl j.central_limit] at ha
  exact j.adjustment.trans ha

end Ray

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
