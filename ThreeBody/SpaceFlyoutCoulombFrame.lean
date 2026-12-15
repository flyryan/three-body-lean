module

public import ThreeBody.SpaceFlyoutCoulombContacts

/-! # Exterior frame for an escaping radial limit -/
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

/-- The time phase and the terminal direction are fixed in ordinary time. -/
structure Frame (M : Masses) (f : ℝ → Triple3) extends Clock M f where
  W : E
  B : E
  d : E
  speed : 0 < ‖W‖
  outer : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)
  endpt : Offset M f W B
  unit : ‖d‖ = 1
  elements : Tracks 2 (lenz M f) (fun _ => -d)
  follows : Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • d)

theorem frame (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hs : ¬Detection.Hyperbolic M D f) :
    ∃ g : Frame M f, g.e = e ∧ g.D = D := by
  obtain ⟨g,W,he,hd,hW,hw,_⟩ := RadialPhase.make_clock H h ((h.singular_iff H).mp hs).1
  obtain ⟨d,hu,h₁,h₂⟩ := g.direction
  have hx := RadialPhase.repeat_line (gm_pos M) g.positive (g.estimate.attach hu h₂)
  obtain ⟨B,hB,_⟩ := offset H.toFlight h hx hw hW
  exact ⟨⟨g,W,B,d,hw,hW,hB,hu,h₁,h₂⟩,he,hd⟩

variable (g : Frame M f)

def Frame.u := epoch M g.W

lemma Frame.ray : Ray M f g.root g.angle g.W g.B g.d :=
  ⟨g.zero,g.speed,g.outer,g.endpt,g.positive,g.unit,g.estimate.attach g.unit g.follows⟩

lemma Frame.repeat : Repeats f (fun t => g.model t • g.d) :=
  RadialPhase.repeat_line (gm_pos M) g.positive g.ray.close

lemma Frame.top : Tendsto g.u atTop atTop := epoch_top M g.W

lemma Frame.travels : Tendsto (fun t => (g.u t)⁻¹ • jacobi M f t) atTop (𝓝 g.W) := by
  have h := (clock_ratio M g.W).smul (g.outer_ray g.outer)
  rw [one_smul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [smul_smul,show t/epoch M g.W t*t⁻¹ = (g.u t)⁻¹ by unfold Frame.u;field_simp]

lemma Frame.drift : Tendsto (fun t => g.u t • ((g.u t)⁻¹ • jacobi M f t-g.W))
    atTop (𝓝 g.B) := by
  apply (show Tendsto _ _ _ from g.endpt).congr'
  filter_upwards [g.top.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  rw [smul_sub,smul_inv_smul₀ ht.ne']
  rfl

lemma Frame.deviation : Tendsto (fun t => lenz M f t+g.d) atTop (𝓝 0) := by
  have h := g.elements.error.limit (by decide)
  simpa only [sub_neg_eq_add] using h

end Tidal.LongRange

end ThreeBody.Space
