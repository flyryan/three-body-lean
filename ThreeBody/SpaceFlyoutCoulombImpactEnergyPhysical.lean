module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyRows
public import ThreeBody.SpaceFlyoutCoulombImpactSixteen

/-! # The recovered sign gives the actual energy on each side -/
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
namespace PairEnergy

theorem energy (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (j : Sight M e D f s d) (k : Sight M e' D' f' t w)
    (same : M.m₂=M.m₃)
    (match12 : Jet 12 (inertiaAt M f) s (inertiaAt M f') t)
    (last : M.m₁ ≤ 11*(M.m₂+M.m₃) ∨ Jet 14 (inertiaAt M f) s (inertiaAt M f') t) :
    e=e' := by
  obtain ⟨L,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  have j₀ := physical j cL H (H.position ▸ regular_start H)
  have k₀ := physical k cL H' (H'.position ▸ regular_start H')
  have r₁ := j.radius_pos
  have r₂ := k.radius_pos
  have hr : ‖jacobi M f s‖=‖jacobi M f' t‖ := by
    have hI := match12.size
    rw [j.inertia,k.inertia] at hI
    exact (sq_eq_sq₀ r₁.le r₂.le).mp (mul_left_cancel₀ (outer_pos M).ne' hI)
  unfold Physical at j₀ k₀
  rw [←hr] at k₀
  have hp := M.grav
  have ha := M.h₁
  have hu := inner_pos M
  have hm := outer_pos M
  have hl := Flyout.left_pos M
  have ht := Flyout.right_pos M
  have hg : M.G*M.m₁/‖jacobi M f s‖^3 ≤ M.G*M.total/‖jacobi M f s‖^3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold Masses.total
    linarith only [M.h₂,M.h₃]
  have h0 : left M-right M=0 := by simp [left,right,same]
  have htie := (term_jet _ _ _ _ 12).mp match12
  have hlast := last.imp
    (show M.m₁ ≤ 11*(M.m₂+M.m₃) → 12*(M.G*M.m₁/‖jacobi M f s‖^3) ≤ 11*(M.G*M.total/‖jacobi M f s‖^3) from by
      intro bound
      rw [←mul_div_assoc,←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold Masses.total
      linarith only [mul_le_mul_of_nonneg_left bound hp.le])
    fun he => (term_jet _ _ _ _ 14).mp he 14 le_rfl
  obtain ⟨hh,hv⟩ := resolve j₀ k₀ (by positivity) (by positivity)
    (by positivity) hg (by positivity) (by simp [third,h0]) (by simp [third,h0]) htie hlast
  have he₁ := Site.inner_energy M e f s
  have he₂ := Site.inner_energy M e' f' t
  rw [j.exterior_at] at he₁
  rw [k.exterior_at,←hr] at he₂
  have hh₁ := mul_left_cancel₀ (show (9:ℝ)≠0 by norm_num)
    ((div_left_inj₀ (by positivity : 5*L^2 ≠ 0)).mp hh)
  have hv₁ := (div_left_inj₀ (pow_ne_zero 2 r₁.ne')).mp hv
  rw [hh₁,hv₁] at he₁
  linarith only [he₁,he₂]

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
