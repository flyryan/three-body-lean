module

public import ThreeBody.SpaceFlyoutCoulombDriven

/-! # Terminal symmetry from coupled spin, element and transverse-force bounds -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

open Asymptotics
variable {p q m : ℝ → ℝ} {F H : ℝ → E}

variable (g : Frame M f) (π₀ : E →L[ℝ] E)

def ExteriorControl :=
  (fun t : ℝ => t^3 • π₀ (force M f t)) =O[atTop] (defect g π₀)

lemma Frame.projected_zero (hw : π₀ g.W = 0) (hb : π₀ g.B = 0) :
    Tendsto (fun t => π₀ (jacobi M f t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => jacobi M f t - g.u t • g.W) atTop (𝓝 g.B) := g.endpt
  simpa only [Function.comp_def,map_sub,map_smul,hw,hb,smul_zero,sub_zero] using
    π₀.continuous.continuousAt.tendsto.comp ht

lemma Frame.exterior_small (hw : π₀ g.W = 0) (hb : π₀ g.B = 0)
    (he : ExteriorControl g π₀) :
    Controlled (defect g π₀) (fun t => π₀ (jacobi M f t)) := by
  have hv : Tendsto (fun t => π₀ (deriv (jacobi M f) t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,hw] using π₀.continuous.continuousAt.tendsto.comp g.outer
  apply control_second (defect_pos g π₀) (g.projected_zero π₀ hw hb) hv _ _ he
  · filter_upwards [motion g.law g.tail.outcome] with t ht
    exact π₀.hasFDerivAt.comp_hasDerivAt t ht.1
  filter_upwards [motion g.law g.tail.outcome] with t ht
  exact π₀.hasFDerivAt.comp_hasDerivAt t ht.2

theorem Frame.rigid (hw : π₀ g.W = 0) (hb : π₀ g.B = 0)
    (hi : TorqueControl g π₀) (he : ExteriorControl g π₀) :
    ∀ᶠ t in atTop, pair (f t) = lengthAt f t • g.d ∧ π₀ (jacobi M f t) = 0 := by
  have hp : Tendsto (defect g π₀) atTop (𝓝 0) := by
    simpa only [norm_zero,add_zero] using! (g.zero.norm.add g.deviation.norm).add
      (g.projected_zero π₀ hw hb).norm
  have hh := contracts rfl hp (g.spin_small_defect hi) (g.lenz_small_defect hi)
    (g.exterior_small π₀ hw hb he)
  filter_upwards [hh,g.late] with t ht hT
  refine ⟨?_,ht.2.2⟩
  have hL := g.vector_dist hT
  rw [ht.1,norm_zero,mul_zero,zero_div] at hL
  have hz := eq_neg_of_add_eq_zero_left ht.2.1
  rw [hz,smul_neg,←sub_eq_add_neg] at hL
  exact sub_eq_zero.mp (norm_eq_zero.mp hL)

end Tidal.LongRange

end ThreeBody.Space
