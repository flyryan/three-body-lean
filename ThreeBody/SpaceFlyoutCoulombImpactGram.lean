module

public import ThreeBody.SpaceFlyoutCoulombImpactRigidity

/-! # The binary Gram data determine a fixed orthogonal frame, also for degenerate spans -/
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

open scoped InnerProductSpace

def flipTo (x y : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x-y))ᗮ.reflection

lemma flipTo_fix (h : ⟪w,x⟫=⟪w,y⟫) : flipTo x y w=w := by
  apply (Submodule.reflection_eq_self_iff _).mpr
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,h,sub_self]

lemma flipTo_maps (h : ‖x‖=‖y‖) : flipTo x y x=y := Submodule.reflection_sub h

lemma fit_two (h : ‖x‖=‖A‖) (k : ‖y‖=‖B‖) (hxy : ⟪x,y⟫=⟪A,B⟫) :
    ∃ O : E ≃ₗᵢ[ℝ] E, O x=A ∧ O y=B := by
  let F := flipTo x A
  have hf : F x=A := flipTo_maps h
  refine ⟨F.trans (flipTo (F y) B),?_,?_⟩
  case refine_2 => rw [LinearIsometryEquiv.trans_apply,flipTo_maps ((F.norm_map y).trans k)]
  rw [LinearIsometryEquiv.trans_apply,←hf]
  apply flipTo_fix
  rw [F.inner_map_map,hxy,hf]

structure Gram (x y d A B w : E) : Prop where
  nx : ‖x‖=‖A‖
  ny : ‖y‖=‖B‖
  nd : ‖d‖=‖w‖
  xy : ⟪x,y⟫=⟪A,B⟫
  xd : ⟪x,d⟫=⟪A,w⟫
  yd : ⟪y,d⟫=⟪B,w⟫

theorem Gram.fit (h : Gram x y d A B w) :
    ∃ O : E ≃ₗᵢ[ℝ] E, O x=A ∧ O y=B ∧ O d=w := by
  obtain ⟨O,ho,hy⟩ := fit_two h.nx h.ny h.xy
  refine ⟨O.trans (flipTo (O d) w),?_,?_,?_⟩
  case refine_3 => rw [LinearIsometryEquiv.trans_apply,flipTo_maps ((O.norm_map d).trans h.nd)]
  · rw [LinearIsometryEquiv.trans_apply,←ho]
    apply flipTo_fix
    rw [O.inner_map_map,h.xd,ho]
  rw [LinearIsometryEquiv.trans_apply,←hy]
  apply flipTo_fix
  rw [O.inner_map_map,h.yd,hy]

end Impact

end Tidal.LongRange

end ThreeBody.Space
