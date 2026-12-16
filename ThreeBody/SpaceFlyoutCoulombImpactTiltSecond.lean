module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltFirst

/-! # Realizing the smaller mass contrast at identical gravity -/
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
namespace Tilted
lemma second_system {G : ℝ} (hG : 0<G) :
    ∃ (M : Masses) (R ℓ : ℝ), M.G=G ∧ Setting M R ℓ two ∧ M.m₂<2*M.m₃ := by
  have kp : 0<k₀ := by linarith only [k_bounds.1]
  let b := (2*k₀+z₀)/(4*k₀)
  let c := (2*k₀-z₀)/(4*k₀)
  have hb : 65/100<b := by
    apply (lt_div_iff₀ (show 0<4*k₀ by positivity)).mpr
    linarith only [k_bounds.2,z_bounds.1]
  have hc : 34/100<c := by
    apply (lt_div_iff₀ (show 0<4*k₀ by positivity)).mpr
    linarith only [k_bounds.1,z_bounds.2]
  have hb₀ : 0<b := by linarith only [hb]
  have hc₀ : 0<c := by linarith only [hc]
  have hbc : b+c=1 := by unfold b c; field_simp; ring
  have hh : 0<3*h₀ := by linarith only [h_bounds.1]
  have hd : 0<g₀-3*h₀ := by linarith only [h_bounds.2,g_bounds.1]
  obtain ⟨M,R,hg',u⟩ := build hG hh (by linarith only [hd]) hb₀ hc₀ hbc
  have hL : b*c*k₀^2=3/16 := by
    unfold b c
    rw [div_mul_div_comm,show (2*k₀+z₀)*(2*k₀-z₀)=4*k₀^2-z₀^2 by ring]
    field_simp
    nlinarith only [angle,squared]
  refine ⟨M,R,k₀*R,hg',u.setting two kp ?_ ?_ ?_ ?_ ?_,?_⟩
  · unfold g₀ h₀
    ring
  · rw [hL,←weight]; ring
  · have ht : c<35/100 := by linarith only [hb,hbc]
    linarith only [mul_lt_mul_of_pos_right ht hd,g_bounds.2,h_bounds.1]
  · linarith only [mul_lt_mul_of_pos_right hb hd,g_bounds.1,h_bounds.2]
  · rw [hL,show (b-c)*k₀=z₀/2 by unfold b c; field_simp; ring]
    rfl
  apply u.transports
  rw [show M.G*(2*M.m₃)/R^3=2*(M.G*M.m₃/R^3) by ring,
    u.third_mass,u.second_mass,←mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith only [hc,hbc]) hd

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
