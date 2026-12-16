module

public import ThreeBody.SpaceFlyoutCoulombImpactDeflect

/-! # Projected spectator kinematics through second order -/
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

def aim (M : Masses) (f : ℝ → Triple3) (t : ℝ) := ⟪jacobi M f t,rayAt f t⟫
def along (M : Masses) (f : ℝ → Triple3) (t : ℝ) := ⟪deriv (jacobi M f) t,rayAt f t⟫

def tug (M : Masses) (x d : E) := -(Detection.gravity M)*⟪x,d⟫/‖x‖^3

def deflection (M : Masses) (x d : E) := (tug M x d+glint M x d)/2

namespace Sight
variable (j : Sight M e D f τ d)
include j


lemma aim_limit : Tendsto (aim M f) (𝓝[≠] τ) (𝓝 ⟪jacobi M f τ,d⟫) :=
  ((Ejection.spectator_diff j.law j.separate).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).inner (𝕜:=ℝ) j.ray

lemma along_limit : Tendsto (along M f) (𝓝[≠] τ) (𝓝 ⟪deriv (jacobi M f) τ,d⟫) :=
  ((Ejection.spectator_law j.flight j.here j.separate).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).inner (𝕜:=ℝ) j.ray

lemma along_rate :
    Tendsto (fun t => (along M f t-⟪deriv (jacobi M f) τ,d⟫)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (tug M (jacobi M f τ) d)) := by
  have hk := (Ejection.spectator_law j.flight j.here j.separate).inner ℝ j.direction_rate
  rw [direction_here,inner_zero_right,zero_add,j.force_at] at hk
  have he : ⟪Detection.gravity M • pull (-jacobi M f τ),d⟫=tug M (jacobi M f τ) d := by
    rw [pull,tug,real_inner_smul_left,real_inner_smul_left,norm_neg,inner_neg_left]
    ring
  rw [he] at hk
  apply hk.tendsto_slope.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field,direction_here,direction,ite_eq_right (show t ≠ τ from ht)]
  rfl

theorem aim_second :
    Tendsto (fun t => (aim M f t-⟪jacobi M f τ,d⟫-⟪deriv (jacobi M f) τ,d⟫*(t-τ))/(t-τ)^2)
      (𝓝[≠] τ) (𝓝 (deflection M (jacobi M f τ) d)) := by
  have hx : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => aim M f u-⟪jacobi M f τ,d⟫-⟪deriv (jacobi M f) τ,d⟫*(u-τ))
      (along M f t-⟪deriv (jacobi M f) τ,d⟫+⟪jacobi M f t,twist f t⟫) t := by
    filter_upwards [j.vicinity,j.ray_rate] with t ht hu
    obtain ⟨ha,_,hc⟩ := (ordinary_edges _).mp ht.2.2.1
    have hh : 0 < separation (f t) :=
      lt_min (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (by rw [←neg_sub]; exact neg_ne_zero.mpr hc))
    convert! (((Ejection.spectator_diff ht.2.1 hh).hasDerivAt.inner ℝ hu).sub_const
      ⟪jacobi M f τ,d⟫).sub (((hasDerivAt_id' t).sub_const τ).const_mul
        ⟪deriv (jacobi M f) τ,d⟫) using 1
    rw [along]
    ring
  have hy : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => (u-τ)^2) (2*(t-τ)) t :=
    Eventually.of_forall fun t => by simpa using! ((hasDerivAt_id' t).sub_const τ).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE hx hy ?_ ?_ (by simpa using (nearby τ).pow 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  · simpa using (j.aim_limit.sub_const ⟪jacobi M f τ,d⟫).sub
      ((nearby τ).const_mul ⟪deriv (jacobi M f) τ,d⟫)
  apply ((j.along_rate.add j.bending).div_const 2).congr'
  filter_upwards with t
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
