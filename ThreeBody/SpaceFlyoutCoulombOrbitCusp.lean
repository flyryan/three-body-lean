module

public import ThreeBody.SpaceFlyoutCoulombOrbitAxis

/-! # A fixed radial phase with pointwise error bounded even at a collision -/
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

/-- Displacement error is O(t^(-2/3)), including any zeros of either path. -/
def Cusp (X Y : ℝ → E) := Decay 2 (fun t => ‖X t-Y t‖^3)

lemma Cusp.limit (h : Cusp X Y) : Tendsto (fun t => X t-Y t) atTop (𝓝 0) := by
  have hh := Decay.limit h (by decide)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds (pow_pos hε 3))] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : (3:ℕ) ≠ 0)).mp ht

lemma Cusp.of_tracks (h : Tracks 1 X Y) : Cusp X Y := by
  have h₁ := h.error.norm
  exact (((h₁.mul h₁).mul h₁).weaken (show 2 ≤ 1+1+1 by decide)).eq
    (Eventually.of_forall fun _ => by ring)

lemma Cusp.trans (h : Cusp X Y) (g : Cusp Y Z) : Cusp X Z := by
  apply ((Decay.add h g).const_mul 4).dom
  filter_upwards with t
  have hs := RadialPhase.upper_abs_cube ‖X t-Y t‖ ‖Y t-Z t‖
    (le_of_eq (congrArg (fun x : ℝ => x^3) (abs_of_nonneg (norm_nonneg _))))
    (le_of_eq (congrArg (fun x : ℝ => x^3) (abs_of_nonneg (norm_nonneg _))))
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (le_trans hs (le_abs_self _))
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (le_abs_self _)) _

def radialPath (M : Masses) (e : ℝ) (W d : E) (θ t : ℝ) :=
  RadialPhase.radial (gm M) (scale M e W) θ t • d

lemma line_error (a θ φ x : ℝ) (hd : ‖d‖ = 1) (ha : 0 ≤ a) :
    ‖a • locus (cos θ • d) ((-sin θ) • d) (sin θ) (cos θ) φ -
      (a * RadialPhase.profile (x+θ)) • (-d)‖^3 ≤
    28*a^3 * ((φ-roll (sin θ) (cos θ) φ-x)*(φ-roll (sin θ) (cos θ) φ-x)) := by
  rw [locus_line,smul_smul,←sub_smul,norm_smul,norm_neg,hd,mul_one,
    Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg ha,mul_pow,sine_roll]
  have hh := RadialPhase.profile_holder (RadialPhase.mean (φ+θ)) (x+θ)
  rw [RadialPhase.profile,RadialPhase.anomaly_mean] at hh
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg ha 3)).trans ?_
  unfold RadialPhase.mean
  exact le_of_eq (by ring)

lemma Aligned.line (j : Aligned M e D f W A B k l) (h : k^2+l^2 = 1) :
    ∃ d θ, ‖d‖ = 1 ∧ Cusp (rel f) (radialPath M e W d θ) := by
  obtain ⟨θ,rfl,rfl⟩ := circle_angle h
  obtain ⟨d,hd,rfl,rfl⟩ := collapsed_frame j.frame
  refine ⟨-d,θ,(norm_neg _).trans hd,(Cusp.of_tracks j.exact_angle).trans ?_⟩
  apply ((j.angle_residue.mul j.angle_residue).const_mul (28*axis M e W^3)).dom
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity)]
  exact (line_error _ θ _ _ hd j.axis_pos.le).trans (le_abs_self _)

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
