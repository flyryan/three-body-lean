module

public import ThreeBody.SpaceFlyoutCoulombImpactOuterGram

/-! # Persistent alignment fixes the radial sign locally or forces orthogonality -/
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

def Directed (M : Masses) (f : ℝ → Triple3) (t : ℝ) (d : E) (a : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 t, pair (f u)=lengthAt f u • d ∧
    jacobi M f u=(a*‖jacobi M f u‖) • d

def Bearing (M : Masses) (f : ℝ → Triple3) (t : ℝ) (d : E) : Prop :=
  (Directed M f t d 1 ∨ Directed M f t d (-1)) ∨
  (M.m₂=M.m₃ ∧ ⟪jacobi M f t,d⟫=0 ∧ ⟪deriv (jacobi M f) t,d⟫=0)

lemma Sight.signed (j : Sight M e D f t d)
    (hx : ∀ᶠ u in 𝓝 t, pair (f u)=lengthAt f u • d)
    (hy : ∀ᶠ u in 𝓝 t, moment d (jacobi M f u)=0) :
    Directed M f t d 1 ∨ Directed M f t d (-1) := by
  have h₀ : ⟪jacobi M f t,d⟫ ≠ 0 := by
    intro hh
    have ha := collinear j.unit hy.self_of_nhds
    rw [hh,zero_smul] at ha
    exact (norm_pos_iff.mp j.radius_pos) ha
  have h : ContinuousAt (fun u => ⟪jacobi M f u,d⟫) t :=
    (Ejection.spectator_diff j.law j.separate).continuousAt.inner continuousAt_const
  have he : ∀ᶠ u in 𝓝 t, jacobi M f u=⟪jacobi M f u,d⟫ • d ∧
      ‖jacobi M f u‖=|⟪jacobi M f u,d⟫| := by
    filter_upwards [hy] with u hu
    have hv := collinear j.unit hu
    exact ⟨hv,by conv_lhs => rw [hv,norm_smul,j.unit,mul_one,Real.norm_eq_abs]⟩
  rcases h₀.lt_or_gt with ha|ha
  · right
    filter_upwards [hx,he,h.eventually (gt_mem_nhds ha)] with u hu hv hw
    exact ⟨hu,by rw [hv.2,abs_of_neg hw,neg_one_mul,neg_neg]; exact hv.1⟩
  left
  filter_upwards [hx,he,h.eventually (lt_mem_nhds ha)] with u hu hv hw
  exact ⟨hu,by rw [hv.2,abs_of_pos hw,one_mul]; exact hv.1⟩

lemma Sight.normal (j : Sight M e D f t d)
    (hy : ∀ᶠ u in 𝓝 t, ⟪jacobi M f u,d⟫=0) :
    ⟪jacobi M f t,d⟫=0 ∧ ⟪deriv (jacobi M f) t,d⟫=0 := by
  have h := (Ejection.spectator_diff j.law j.separate).hasDerivAt.inner ℝ
    (hasDerivAt_const t d)
  have he := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hy)
  exact ⟨hy.self_of_nhds,by simpa using he⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
