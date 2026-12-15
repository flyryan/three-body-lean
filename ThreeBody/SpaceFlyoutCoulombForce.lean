module

public import ThreeBody.SpaceFlyoutCoulombFrame

/-! # Outer force and inner torque at an arbitrary positive scale -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

def armB (P : Triple3) (k : ℝ) := k⁻¹ • (P.2.1-P.1)
def armC (P : Triple3) (k : ℝ) := k⁻¹ • (P.2.2-P.1)
def weightB (P : Triple3) (k : ℝ) := (‖armB P k‖^3)⁻¹
def weightC (P : Triple3) (k : ℝ) := (‖armC P k‖^3)⁻¹
def weight (M : Masses) (P : Triple3) (k : ℝ) :=
  left M*weightB P k + right M*weightC P k
def kernelFactor (P : Triple3) (k : ℝ) := secant ‖armB P k‖ ‖armC P k‖
def projection (M : Masses) (P : Triple3) :=
  ⟪Flyout.offset M P,pair P⟫+bias M*‖pair P‖^2

lemma arm_sum (M : Masses) (P : Triple3) (k : ℝ) :
    ⟪armB P k+armC P k,pair P⟫ = -2*k⁻¹*projection M P := by
  have h : armB P k+armC P k =
      (-2*k⁻¹) • (Flyout.offset M P + bias M • pair P) := by
    rw [armB,armC,←neg_sub P.1 P.2.1,←neg_sub P.1 P.2.2,Flyout.first M,
      Flyout.second M,bias]
    module
  rw [h,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,projection]

lemma arm_moment (M : Masses) (P : Triple3) (k : ℝ) :
    moment (pair P) (armB P k) = -moment (pair P) (k⁻¹ • Flyout.offset M P) := by
  have hh : moment (pair P) (pair P) = 0 := by ext i;fin_cases i <;> simp [moment] <;> ring
  rw [armB,←neg_sub,Flyout.first M,Average.area_right,
    show moment (pair P) (-(Flyout.offset M P + right M • pair P)) =
      -moment (pair P) (Flyout.offset M P + right M • pair P) by
        simpa only [neg_one_smul] using Average.area_right (pair P) (Flyout.offset M P+right M • pair P) (-1),
    moment_add,Average.area_right,hh,smul_zero,add_zero,Average.area_right,smul_neg]

lemma torque_scaled (M : Masses) (hk : 0 < k) (hp : 0 < separation P) :
    k^3 • moment (pair P) (Bounds.field M P) =
      (2*M.G*M.m₁*kernelFactor P k*(k⁻¹*projection M P)) •
        moment (pair P) (k⁻¹ • Flyout.offset M P) := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  rw [Average.measured M hp,←Average.scaled M _ hk h₁ h₂]
  change torque M (pair P) (armB P k) (armC P k) = _
  rw [torque,arm_sum M,arm_moment M,kernelFactor]
  module

lemma load (M : Masses) (hk : 0 < k) (hp : 0 < separation P) :
    weightC P k-weightB P k = 2*(k⁻¹)^2*kernelFactor P k*projection M P := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  have hb : 0 < ‖armB P k‖ := by
    rw [armB,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le]
    exact mul_pos (inv_pos.mpr hk) h₁
  have hc : 0 < ‖armC P k‖ := by
    rw [armC,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le]
    exact mul_pos (inv_pos.mpr hk) h₂
  have he : armC P k-armB P k = k⁻¹ • pair P := by
    rw [armC,armB,←smul_sub,sub_sub_sub_cancel_right];rfl
  rw [weightC,weightB,←neg_sub,Average.difference hb hc,←Average.squared,he,
    real_inner_smul_right,arm_sum M,kernelFactor]
  ring

end Tidal.LongRange

end ThreeBody.Space
