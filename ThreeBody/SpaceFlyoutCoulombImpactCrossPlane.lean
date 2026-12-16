module

public import ThreeBody.SpaceFlyoutCoulombImpactActualJets

/-! # The interval of normalized transverse velocity projections -/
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
namespace Fork
open Multipole
variable {x' y' d' : E} {P' : Triple3} {z₁ : Imprint}

lemma make_normal (hx : 0<‖x‖) (hy : ¬RadialVector x y) :
    ∃ b c : E, ‖b‖=1 ∧ ‖c‖=1 ∧ ⟪b,c⟫=0 ∧ ⟪x,b⟫=0 ∧ ⟪x,c⟫=0 ∧
      0<⟪y,b⟫ ∧ ⟪y,c⟫=0 := by
  let a := ⟪x,y⟫/‖x‖^2
  let z := y - a • x
  have hz : 0<‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy ⟨a,h⟩)
  have hxz : ⟪x,z⟫=0 := by
    rw [show z=y-a • x from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [a]
    field_simp
    ring
  let u : E := ‖x‖⁻¹ • x
  let b : E := ‖z‖⁻¹ • z
  have un : ‖u‖=1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  have bn : ‖b‖=1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hz.ne']
  have xb : ⟪x,b⟫=0 := by rw [real_inner_smul_right,hxz,mul_zero]
  have yb : 0<⟪y,b⟫ := by
    rw [show y=z+a • x from (sub_add_cancel _ _).symm,
      inner_add_left,real_inner_smul_left,xb,mul_zero,add_zero,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    positivity
  let e₁ : E := !₂[1,0,0]
  let e₂ : E := !₂[0,1,0]
  let e₃ : E := !₂[0,0,1]
  have hn (x : E) (h : ⟪x,x⟫=1) : ‖x‖=1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x]
  have h₁ : ‖e₁‖=1 := hn _ (by simp only [PiLp.inner_apply,Fin.sum_univ_three]; norm_num [e₁,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three])
  have h₂ : ‖e₂‖=1 := hn _ (by simp only [PiLp.inner_apply,Fin.sum_univ_three]; norm_num [e₂,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three])
  have h₃ : ‖e₃‖=1 := hn _ (by simp only [PiLp.inner_apply,Fin.sum_univ_three]; norm_num [e₃,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three])
  obtain ⟨O,hu,hb⟩ := fit_two (un.trans h₁.symm) (bn.trans h₂.symm) (by
    rw [real_inner_smul_left,xb,mul_zero]
    norm_num [e₁,e₂,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three])
  let c := O.symm e₃
  have bc : ⟪b,c⟫=0 := by
    rw [←O.inner_map_map b c,hb,show O c=e₃ from O.apply_symm_apply e₃]
    norm_num [e₂,e₃,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  have xc : ⟪x,c⟫=0 := by
    have h : ⟪u,c⟫=0 := by
      rw [←O.inner_map_map u c,hu,show O c=e₃ from O.apply_symm_apply e₃]
      norm_num [e₁,e₃,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
    rw [real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hx.ne')
  refine ⟨b,c,bn,(O.symm.norm_map e₃).trans h₃,bc,xb,xc,yb,?_⟩
  have zc : ⟪z,c⟫=0 := by
    rw [real_inner_smul_left] at bc
    exact (mul_eq_zero.mp bc).resolve_left (inv_ne_zero hz.ne')
  rw [show y=z+a • x from (sub_add_cancel _ _).symm,
    inner_add_left,real_inner_smul_left,xc,zc,mul_zero,add_zero]

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
