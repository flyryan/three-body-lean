module

public import ThreeBody.SpaceFlyoutCoulombRipple

/-! # A surviving mean from the normal component of the exterior acceleration -/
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
open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile profile_cont)
variable {ν : ℝ}

variable (g : Frame M f)

def fourth := (-5/8*recoil g*g.axis^2) • mainArm g

def swell (t : ℝ) := ripple₄ g t • mainArm g + fourth g

lemma Frame.swell_bound : Bdd (swell g) := by
  obtain ⟨b,hb⟩ := g.ripple₄_bound
  refine ⟨b*‖mainArm g‖+‖fourth g‖,fun t => (norm_add_le _ _).trans ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)) le_rfl

lemma Frame.swell_rate (hz : projected M g.axis g.B g.d = 0) (t : ℝ) :
    HasDerivAt (swell g) (transverse g (g.model t)) t :=
  ((g.ripple₄_rate hz t).smul_const (mainArm g)).add_const _

lemma Frame.mode_cancel (hz : projected M g.axis g.B g.d = 0) (x : E) :
    Cancels (fun t => modeWeight g (g.model t) • x) := by
  obtain ⟨b,hb⟩ := g.ripple₄_bound
  refine ⟨fun t => ripple₄ g t • x,⟨b*‖x‖,?_⟩,fun t => (g.ripple₄_rate hz t).smul_const x⟩
  intro t
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem Frame.fifth_cancel (hz : projected M g.axis g.B g.d = 0) :
    Cancels (fun t => fifth g (g.model t)+(4:ℝ) • swell g t) := by
  have hh := cancels_scalar Average.centered_cont ⟨4,Average.square_bound⟩ g.rate_pos
    (recoil g*g.axis^2) g.angle (mainArm g)
  have h := (hh.add (g.mode_cancel hz (nextArm g))).add (g.ripple₄_cancels ((4:ℝ) • mainArm g))
  convert! h using 1
  ext t : 1
  simp only [fifth,swell,fourth,g.model_eq,Average.centered]
  module

end Tidal.LongRange

end ThreeBody.Space
