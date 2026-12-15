module

public import ThreeBody.SpaceFlyoutCoulombTransverse

/-! # A bound on turning of the eccentricity vector without unbounded speeds -/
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

/-- The rate of the eccentricity vector splits into a spin term and a torque term.
This is an identity of arbitrary vectors, with no division by distance. -/
lemma reaction_split (k : ℝ) (x y w : E) :
    reaction k x y w = k⁻¹ •
      (moment w (moment x y) + moment y (moment x w)) := by
  ext i
  fin_cases i <;> simp [reaction,moment,dot3,div_eq_mul_inv] <;> ring

lemma reaction_estimate (hk : 0 < k)
    (h : ‖a • moment x w‖ ≤ b*‖x‖) :
    ‖a • reaction k x y w‖ ≤ k⁻¹ *
      (‖a • w‖ * ‖moment x y‖ + b * (‖x‖*‖y‖)) := by
  rw [reaction_split,smul_comm a,smul_add,←moment_scale,←Average.area_right,
    norm_smul_of_nonneg (inv_pos.mpr hk).le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hk).le
  apply (norm_add_le _ _).trans
  apply add_le_add (Burrau.moment_le _ _)
  exact (Burrau.moment_le _ _).trans ((mul_le_mul_of_nonneg_left h
    (norm_nonneg _)).trans_eq (by ring))

def coupling (M : Masses) (P : Triple3) (k : ℝ) :=
  2*M.G*M.m₁*kernelFactor P k*(k⁻¹*projection M P)

lemma torque_bound (M : Masses) (hk : 0 < k) (hp : 0 < separation P) :
    ‖k^3 • moment (pair P) (Bounds.field M P)‖ ≤
      (|coupling M P k| * ‖k⁻¹ • Flyout.offset M P‖)*‖pair P‖ := by
  rw [torque_scaled M hk hp,norm_smul,Real.norm_eq_abs,coupling]
  exact (mul_le_mul_of_nonneg_left (Burrau.moment_le _ _)
    (abs_nonneg _)).trans_eq (by ring)

lemma scaled_reaction (M : Masses) (hk : 0 < k) (hp : 0 < separation (f t)) :
    ‖k^3 • response M f t‖ ≤ (gm M)⁻¹ *
      (‖k^3 • Bounds.field M (f t)‖*‖BoundedPair.turn f t‖ +
        (|coupling M (f t) k| * ‖k⁻¹ • jacobi M f t‖) *
          (lengthAt f t * ‖pair (deriv f t)‖)) :=
  reaction_estimate (gm_pos M) (torque_bound M hk hp)

end Tidal.LongRange

end ThreeBody.Space
