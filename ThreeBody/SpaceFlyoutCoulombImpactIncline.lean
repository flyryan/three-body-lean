module

public import ThreeBody.SpaceFlyoutCoulombImpactNine

/-! # Resolving the ray from the first two directional projections -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}
open Congruence.Transpose (swap)
open ThreeBody.Relabel (reverse)
variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

lemma Nine.product (h : Nine (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) :
    ⟪jacobi M f s,d⟫*⟪deriv (jacobi M f) s,d⟫=
      ⟪jacobi M f' t,w⟫*⟪deriv (jacobi M f') t,w⟫ := by
  have hg := (h.eight.seven.fixed j k).1
  have he := h.rate j k
  rw [tideRate,tideRate,←hg.nx,←hg.xy,←h.eight.seven.projection_sq j k,
    mul_assoc (6:ℝ),mul_assoc (6:ℝ)] at he
  exact mul_left_cancel₀ (by norm_num : (6:ℝ)≠0)
    ((div_left_inj₀ (pow_pos j.radius_pos 5).ne').mp
      (add_right_cancel (mul_left_cancel₀ (mul_pos M.grav M.h₁).ne' he)))

lemma Nine.inclined (h : Nine (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) (hz : ⟪jacobi M f s,d⟫ ≠ 0) :
    Picture M f f' s t d w ∨
      ((M.m₂=M.m₃ ∨ Nodal (jacobi M f s) d) ∧ Picture M f f' s t d (-w)) := by
  have hg := (h.eight.seven.fixed j k).1
  have hv := h.product j k
  have hu : ‖d‖=‖w‖ := j.unit.trans k.unit.symm
  by_cases he : ⟪jacobi M f s,d⟫=⟪jacobi M f' t,w⟫
  · rw [←he] at hv
    exact .inl ⟨hg.nx,hg.ny,hu,hg.xy,he,mul_left_cancel₀ hz hv⟩
  have hr := (sq_eq_sq_iff_eq_or_eq_neg.mp (h.eight.seven.projection_sq j k)).resolve_left he
  have hh : M.m₂=M.m₃ ∨ Nodal (jacobi M f s) d :=
    or_iff_not_imp_left.mpr fun hm => of_not_not fun hn => he (h.eight.projection j k hm hn)
  refine .inr ⟨hh,hg.nx,hg.ny,by rw [hu,norm_neg],hg.xy,
    by rw [inner_neg_right,hr],mul_left_cancel₀ hz ?_⟩
  rw [hv,hr,inner_neg_right,neg_mul_neg]

/-- Known masses, gravity and energy. Both sites use the same colliding pair.
No condition is imposed on the spectator's velocity or the dimension of its span. -/
theorem Nine.resolve (h : Nine (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (H : Complete M e D f) (H' : Complete M e D' f')
    (hz : ⟪jacobi M f s,d⟫ ≠ 0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f s) d) :
    Resolved M D D' f f' s t := by
  rcases h.inclined j k hz with hp | ⟨hc,hp⟩
  · exact .inl (j.concurrent k H H' hp)
  have he : M.m₂=M.m₃ :=
    hc.elim id fun ha => of_not_not fun hb => hn hb ha
  exact .inr ⟨he,j.swapped k H H' hp he⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
