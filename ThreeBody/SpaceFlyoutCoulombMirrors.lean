module

public import ThreeBody.SpaceFlyoutCoulombRelabel

/-! # Two orthogonal symmetries with a prescribed axis -/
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
open Flyout (left right)
variable {j : ℝ → Triple3} {Z : Triple3}

def mirror (hd : ‖d‖ = 1) : E →ₗᵢ[ℝ] E where
  toFun x := x-(2*⟪x,d⟫) • d
  map_add' x y := by rw [inner_add_left];module
  map_smul' c x := by rw [real_inner_smul_left,RingHom.id_apply];module
  norm_map' x := by
    change ‖x-(2*⟪x,d⟫) • d‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hd,mul_one,sq_abs]
    ring

def halfTurn (hd : ‖d‖ = 1) : E →ₗᵢ[ℝ] E where
  toFun x := -mirror hd x
  map_add' x y := by rw [map_add];abel
  map_smul' c x := by simp only [map_smul,RingHom.id_apply,smul_neg]
  norm_map' x := by
    change ‖-mirror hd x‖ = ‖x‖
    rw [norm_neg,LinearIsometry.norm_map]

lemma mirror_fixed (hd : ‖d‖ = 1) (x : E) :
    mirror hd x = x ↔ ⟪x,d⟫ = 0 := by
  have hn := norm_ne_zero_iff.mp (by rw [hd];exact one_ne_zero : ‖d‖ ≠ 0)
  change x-(2*⟪x,d⟫) • d = x ↔ _
  rw [sub_eq_self,smul_eq_zero,mul_eq_zero,or_iff_right two_ne_zero,or_iff_left hn]

lemma half_fixed (hd : ‖d‖ = 1) (x : E) :
    halfTurn hd x = x ↔ moment d x = 0 := by
  change -(x-(2*⟪x,d⟫) • d) = x ↔ _
  constructor
  · intro h
    have hx : x = ⟪x,d⟫ • d := by
      linear_combination (norm:=module) (-1/2:ℝ) • h
    nth_rw 1 [hx]
    rw [Average.area_right,moment_self,smul_zero]
  intro h
  conv_rhs => rw [collinear hd h]
  nth_rw 1 [collinear hd h]
  module

lemma signed_fixed (hd : ‖d‖ = 1) (x : E) :
    mirror hd (-x) = x ↔ moment d x = 0 := by
  rw [map_neg]
  exact half_fixed hd x

end Tidal.LongRange

end ThreeBody.Space
