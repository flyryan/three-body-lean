module

public import ThreeBody.SpaceFlyoutWaveRoot

/-! # Planar forces and kinetic quantities in complex coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
def xy (x : E) : ℂ := ⟨x 0,x 1⟩

lemma xy_deriv {F : ℝ → E} (H : HasDerivAt F x t) :
    HasDerivAt (fun z => xy (F z)) (xy x) t := by
  have hc (i : Fin 3) : HasDerivAt (fun z => F z i) (x i) t :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) i).hasFDerivAt.comp_hasDerivAt t H
  convert! (hc 0).ofReal_comp.add ((hc 1).ofReal_comp.mul_const Complex.I) using 1
  · funext y;apply Complex.ext <;> simp [xy]
  apply Complex.ext <;> simp [xy]

lemma xy_smul (a : ℝ) (x : E) : xy (a • x) = a * xy x := by apply Complex.ext <;> simp [xy]
lemma xy_add (x y : E) : xy (x+y) = xy x + xy y := by apply Complex.ext <;> simp [xy]
lemma xy_sub (x y : E) : xy (x-y) = xy x - xy y := by apply Complex.ext <;> simp [xy]

lemma xy_norm (hx : x 2 = 0) : ‖xy x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3,hx,Complex.sq_norm,Complex.normSq_apply]
  simp [xy,sq]

lemma xy_dot (hx : x 2 = 0) (y : E) : (conj (xy x)*xy y).re = ⟪x,y⟫ := by
  simp [xy,dot3,hx]

lemma xy_det (x y : E) : (conj (xy x)*xy y).im = moment x y 2 := by
  simp [xy,moment]
  ring

lemma flat_all (h : planar P) : P.1 2 = 0 ∧ P.2.1 2 = 0 ∧ P.2.2 2 = 0 := by
  have h₁ := congrArg (fun a => a.1 2) h
  have h₂ := congrArg (fun a => a.2.1 2) h
  have h₃ := congrArg (fun a => a.2.2 2) h
  simp [Ejection.Frame.send,mirror] at h₁ h₂ h₃
  exact ⟨by linarith,by linarith,by linarith⟩

lemma flat_outer (h : planar P) : Flyout.offset mass P 2 = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := flat_all h
  simp [Flyout.offset,pair,h₁,h₂,h₃]

def pullC (z : ℂ) : ℂ := z / (‖z‖:ℂ)^3
def fC (x y : ℂ) := pullC (y-x/2) - pullC (y+x/2)
def gC (x y : ℂ) := -(3/2:ℂ)*(pullC (y-x/2) + pullC (y+x/2))

lemma project_pull (hx : x 2 = 0) : xy (pull x) = pullC (xy x) := by
  rw [pull,xy_smul,pullC,xy_norm hx]
  push_cast
  ring

lemma pull_neg (z : ℂ) : pullC (-z) = -pullC z := by rw [pullC,pullC,norm_neg,neg_div]

lemma minus_eq (P : Triple3) :
    xy (P.2.2-P.1) = -(xy (Flyout.offset mass P) - xy (pair P) /2) := by
  rw [←neg_sub,show - (P.1 - P.2.2) = (-1:ℝ) • (P.1-P.2.2) by simp,
    Flyout.second mass,Tilt.Kick.left_half,xy_smul,xy_add,xy_smul]
  push_cast
  ring

lemma plus_eq (P : Triple3) :
    xy (P.2.1-P.1) = -(xy (Flyout.offset mass P) + xy (pair P) /2) := by
  rw [show P.2.1-P.1 = (-1:ℝ) • (P.1-P.2.1) by simp,
    Flyout.first mass,Tilt.Kick.right_half,xy_smul,xy_add,xy_smul]
  push_cast
  ring

end Tidal.Shooting.Wave

end ThreeBody.Space
