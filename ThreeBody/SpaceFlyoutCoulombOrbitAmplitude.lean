module

public import ThreeBody.SpaceFlyoutCoulombOrbitCalendar

/-! # The displacement law measured by the mass-weighted inner radius -/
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

lemma polar (k l : ℝ) :
    ∃ θ : ℝ, k = √(k^2+l^2)*sin θ ∧ l = √(k^2+l^2)*cos θ := by
  let z : ℂ := ⟨l,k⟩
  have hz : ‖z‖ = √(k^2+l^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(l*l+k*k) = _
    rw [←sq,←sq,add_comm]
  by_cases h : z = 0
  · have hk : k = 0 := congrArg Complex.im h
    have hl : l = 0 := congrArg Complex.re h
    exact ⟨0,by simp [hk,hl],by simp [hk,hl]⟩
  exact ⟨z.arg, by rw [←hz,Complex.sin_arg,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)],
    by rw [←hz,Complex.cos_arg h,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]⟩

lemma ellipse_law (o : Scattering.Ellipse) (hk : 0 < k) (hl : 0 < l) :
    ∃ θ, RadiusLaw (k/l^2) (l^3/k) o.ecc θ (fun t => ‖o.position k l t‖) := by
  obtain ⟨θ,hp,hq⟩ := polar o.p o.q
  change o.p = o.ecc * sin θ at hp
  change o.q = o.ecc * cos θ at hq
  have he : o.ecc < 1 := sub_pos.mp o.floor_pos
  refine ⟨θ,div_pos hk (sq_pos_of_pos hl),div_pos (pow_pos hl _) hk,
    ⟨Real.sqrt_nonneg _,he.le⟩,fun t => ?_⟩
  let u := o.angle (l^3/k) t
  have hs : o.rise u = o.ecc*sin (u+θ) := by
    change roll o.p o.q u = _
    rw [←sine_roll,hp,hq]
    simp only [Scattering.turn,smul_eq_mul,Scattering.Ellipse.ecc]
    ring
  have hc : o.fall u = o.ecc*cos (u+θ) := by
    change side o.p o.q u = _
    rw [←cosine_side,hp,hq]
    simp only [side,smul_eq_mul,Scattering.Ellipse.ecc]
    ring
  refine ⟨u+θ,?_,?_⟩
  · have hu : u-o.rise u = l^3/k*t := o.solved _
    linarith only [hu,hs]
  · rw [o.radius hk hl,←hc]
    rfl

lemma radial_law (hd : ‖d‖ = 1) (θ : ℝ) (hk : 0 < k) (hl : 0 < l) :
    RadiusLaw (k/l^2) (l^3/k) 1 θ
      (fun t => ‖RadialPhase.radial k l θ t • d‖) := by
  refine ⟨div_pos hk (sq_pos_of_pos hl),div_pos (pow_pos hl _) hk,⟨zero_le_one,le_rfl⟩,
    fun t => ⟨RadialPhase.anomaly (l^3/k*t+θ),?_,?_⟩⟩
  · rw [one_mul]
    exact RadialPhase.mean_anomaly _
  · rw [norm_smul,hd,mul_one,one_mul,RadialPhase.radial,
      Real.norm_of_nonneg (mul_nonneg (div_pos hk (sq_pos_of_pos hl)).le
        (RadialPhase.profile_nonnegative _))]
    rfl

theorem profile_radius (j : Ray M e D f W) (h : Prediction M e W f X) :
    ∃ δ θ, RadiusLaw (axis M e W) (rate M e W) δ θ (fun t => ‖X t‖) := by
  rcases h.model with ⟨o,rfl,_⟩|⟨d,θ,hd,rfl,_⟩
  · exact ⟨o.ecc,ellipse_law o (gm_pos M) j.positive⟩
  exact ⟨1,θ,radial_law hd θ (gm_pos M) j.positive⟩

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
