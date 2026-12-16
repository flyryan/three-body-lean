module

public import ThreeBody.SpaceFlyoutCoulombImpactFixed

/-! # Only reversal of the directed inner edge can be ambiguous -/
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

lemma gram_on_ray (h : OuterGram x y A B) (hd : ‖d‖=1) (hw : ‖w‖=1) (ha : a≠0)
    (hx : x=a • d) (hA : A=a • w) : Gram x y d A B w := by
  refine ⟨h.nx,h.ny,hd.trans hw.symm,h.xy,?_,?_⟩
  · rw [hx,hA,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hd,hw]
  have hxy := h.xy
  rw [hx,hA,real_inner_smul_left,real_inner_smul_left] at hxy
  rw [real_inner_comm d y,real_inner_comm w B]
  exact mul_left_cancel₀ ha hxy

def Crossed (M : Masses) (f f' : ℝ → Triple3) (s t : ℝ) (d w : E) : Prop :=
  (Directed M f s d 1 ∧ Directed M f' t w (-1)) ∨
    (Directed M f s d (-1) ∧ Directed M f' t w 1)

lemma Bearing.analyze (j : Sight M e D f s d) (k : Sight M e' D' f' t w)
    (hj : Bearing M f s d) (hk : Bearing M f' t w)
    (h : OuterGram (jacobi M f s) (deriv (jacobi M f) s)
      (jacobi M f' t) (deriv (jacobi M f') t))
    (hA : aspect (jacobi M f s) d=aspect (jacobi M f' t) w) :
    Picture M f f' s t d w ∨ (Crossed M f f' s t d w ∧ Picture M f f' s t d (-w)) := by
  rcases hj with (h₁|h₁)|⟨_,hx,hy⟩ <;> rcases hk with (h₂|h₂)|⟨_,ha,hb⟩
  · left
    exact gram_on_ray h j.unit k.unit j.radius_pos.ne'
      (by simpa using h₁.self_of_nhds.2) (by rw [h.nx];simpa using h₂.self_of_nhds.2)
  · right
    refine ⟨Or.inl ⟨h₁,h₂⟩,gram_on_ray h j.unit ((norm_neg w).trans k.unit)
      j.radius_pos.ne' (by simpa using h₁.self_of_nhds.2) ?_⟩
    rw [h.nx]
    simpa using h₂.self_of_nhds.2
  · rw [h₁.aspect_eq j,normal_aspect ha] at hA
    norm_num at hA
  · right
    refine ⟨Or.inr ⟨h₁,h₂⟩,gram_on_ray h j.unit ((norm_neg w).trans k.unit)
      (neg_ne_zero.mpr j.radius_pos.ne') (by simpa using h₁.self_of_nhds.2) ?_⟩
    rw [h.nx]
    simpa using h₂.self_of_nhds.2
  · left
    exact gram_on_ray h j.unit k.unit (neg_ne_zero.mpr j.radius_pos.ne')
      (by simpa using h₁.self_of_nhds.2) (by rw [h.nx];simpa using h₂.self_of_nhds.2)
  · rw [h₁.aspect_eq j,normal_aspect ha] at hA
    norm_num at hA
  · rw [normal_aspect hx,h₂.aspect_eq k] at hA
    norm_num at hA
  · rw [normal_aspect hx,h₂.aspect_eq k] at hA
    norm_num at hA
  exact Or.inl ⟨h.nx,h.ny,j.unit.trans k.unit.symm,h.xy,hx.trans ha.symm,hy.trans hb.symm⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
