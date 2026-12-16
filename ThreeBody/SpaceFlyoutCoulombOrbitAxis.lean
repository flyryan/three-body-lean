module

public import ThreeBody.SpaceFlyoutCoulombOrbitRegular

/-! # The singular frame reduces to motion on one fixed ray -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
open Scattering (side turn_inverse side_inverse turn_cancel side_cancel)
local notation "roll" => Scattering.turn

lemma circle_angle (h : k^2+l^2 = 1) : ∃ θ : ℝ, sin θ = k ∧ cos θ = l := by
  let z : ℂ := ⟨l,k⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(l*l+k*k) = 1
    rw [←sq,←sq,add_comm,h,Real.sqrt_one]
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ zero_lt_one : 0 < ‖z‖)
  refine ⟨z.arg,?_,?_⟩
  · rw [Complex.sin_arg,hz,div_one]
  · rw [Complex.cos_arg hn,hz,div_one]

lemma sine_roll (a θ : ℝ) : roll (sin θ) (cos θ) a = sin (a+θ) := by
  simp only [Scattering.turn,smul_eq_mul,sin_add,add_comm]

lemma cosine_side (a θ : ℝ) : side (sin θ) (cos θ) a = cos (a+θ) := by
  simp only [side,smul_eq_mul,cos_add]
  ring

lemma collapsed_frame (h : Scattering.Frame A B (sin θ) (cos θ)) :
    ∃ d : E, ‖d‖ = 1 ∧ A = cos θ • d ∧ B = (-sin θ) • d := by
  have hb := h.turning (-θ)
  rw [sine_roll,cosine_side,neg_add_cancel,sin_zero,cos_zero] at hb
  have ha := hb.first
  have hv := hb.second
  have hz : side A B (-θ) = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hv]
  refine ⟨roll A B (-θ),?_,?_,?_⟩
  · nlinarith only [ha,norm_nonneg (roll A B (-θ))]
  · have hx := (turn_inverse A B θ).symm
    rw [hz,Scattering.turn,smul_zero,add_zero] at hx
    exact hx
  · have hx := (side_inverse A B θ).symm
    rw [hz,side,smul_zero,add_zero] at hx
    exact hx

lemma locus_line (d : E) (θ φ : ℝ) :
    locus (cos θ • d) ((-sin θ) • d) (sin θ) (cos θ) φ =
      (1-cos (φ+θ)) • (-d) := by
  have hu : roll (cos θ • d) ((-sin θ) • d) φ = cos (φ+θ) • d := by
    rw [Scattering.turn,cos_add]
    module
  have hv : side (cos θ • d) ((-sin θ) • d) φ = (-sin (φ+θ)) • d := by
    rw [side,sin_add]
    module
  rw [locus,sine_roll,cosine_side,hu,hv,smul_smul,smul_smul,←add_smul,
    smul_neg,←neg_smul]
  congr 1
  linarith only [Real.sin_sq_add_cos_sq (φ+θ)]

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
