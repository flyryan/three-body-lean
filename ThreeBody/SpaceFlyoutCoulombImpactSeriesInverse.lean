module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesProducts

/-! # Analytic reciprocal cube and its first-order scalar equation -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
lemma cube_norm_reg (hx : AnalyticAt ℝ X 0) (hz : ‖X 0‖=1) :
    AnalyticAt ℝ (inverseCube X) 0 := by
  have hn := (hx.contDiffAt.norm ℝ (norm_ne_zero_iff.mp (by rw [hz]; norm_num))).analyticAt
  exact (hn.pow 3).inv (by simp [hz])

lemma cube_norm_rate (hx : AnalyticAt ℝ X 0) (hz : ‖X 0‖=1) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), 2*(⟪X u,X u⟫ * dilate (inverseCube X) u)+
      3*(dilate (fun z => ⟪X z,X z⟫) u * inverseCube X u)=0 := by
  have hp : 0 < ‖X 0‖ := by rw [hz]; norm_num
  filter_upwards [hx.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hx.continuousAt.norm.eventually (lt_mem_nhds hp)).filter_mono
      nhdsWithin_le_nhds] with u hu hh
  have hn : 0 < ‖X u‖ := hh
  have hd := (hu.contDiffAt.norm ℝ (norm_pos_iff.mp hn)).analyticAt.differentiableAt.hasDerivAt
  have he := ((hd.pow 3).inv (pow_pos hn 3).ne').deriv
  have hr := (hd.pow 2).deriv
  rw [dilate,dilate,show (fun z => ⟪X z,X z⟫)=(fun z => ‖X z‖^2) from
    funext (fun _ => real_inner_self_eq_norm_sq _),real_inner_self_eq_norm_sq]
  unfold inverseCube
  change deriv (fun z => (‖X z‖^3)⁻¹) u = _ at he
  change deriv (fun z => ‖X z‖^2) u = _ at hr
  rw [he,hr]
  norm_num [Pi.pow_apply]
  field_simp
  ring

structure Reciprocal (a b : Coeff) : Prop where
  initial : b 0=1
  recurrence : ∀ n : ℕ, 2*convolution a (weight b) n+
    3*convolution (weight a) b n=0

lemma reciprocal {C : Coeff} (hx : AnalyticAt ℝ X 0) (hz : ‖X 0‖=1)
    (he : Expands (fun z => ⟪X z,X z⟫) C) :
    Reciprocal C (term (inverseCube X)) := by
  have hinv := expand (cube_norm_reg hx hz)
  constructor
  · simp [term_zero,inverseCube,hz]
  have h := ((he.mul hinv.delta).scale 2).add ((he.delta.mul hinv).scale 3)
  have hh := h.congr (expand_const 0) (cube_norm_rate hx hz)
  intro n
  simpa only [constant,ite_self] using congrFun hh n

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
