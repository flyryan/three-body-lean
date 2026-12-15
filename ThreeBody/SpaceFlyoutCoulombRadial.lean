module

public import ThreeBody.SpaceFlyoutCoulombBounded

/-! # The two radial coefficients and the unequal-mass contribution -/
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
open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile profile_cont)
variable {ν : ℝ}

lemma moment_add (x y z : E) : moment x (y+z) = moment x y + moment x z := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

lemma moment_scale (x y : E) (a : ℝ) : moment (a • x) y = a • moment x y := by
  simpa only [one_smul,mul_one] using Average.area x y a 1

lemma tangent_add (M : Masses) (W B A d : E) :
    tangent M W (B+A) d = tangent M W B d + tangent M W A d := by
  unfold tangent
  rw [inner_add_left,inner_add_right,moment_add]
  simp only [div_eq_mul_inv]
  module

lemma tangent_scale (M : Masses) (W B d : E) (c r : ℝ) :
    tangent M W (c • B) (r • d) = (c*r^2) • tangent M W B d := by
  unfold tangent
  rw [Average.area,moment_scale,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right]
  simp only [div_eq_mul_inv]
  module

lemma tilted_radial (M : Masses) (W B d : E) (r : ℝ) :
    tilted M W B (r • d) = r^2 • tangent M W B d +
      (bias M*r^3) • tangent M W d d := by
  rw [tilted,tangent_add,smul_smul,tangent_scale]
  have he := tangent_scale M W B d 1 r
  rw [one_smul,one_mul] at he
  rw [he]
  module

/-- The constant part of the spin at order three, for a radial comparison. -/
def driftSpin (M : Masses) (a : ℝ) (W B d : E) :=
  (-1/3:ℝ) • ((5/2*a^2) • tangent M W B d + (bias M*(35/8)*a^3) • tangent M W d d +
    (2*shift M W) • coefficient M a W d)

/-- The offset is measured from the pair's center of mass. The unequal-mass
shift is a fraction of the limiting semimajor axis. -/
def adjusted (M : Masses) (a : ℝ) (B d : E) :=
  B+(7/8*(Flyout.right M-Flyout.left M)*a) • d

lemma driftSpin_eq (M : Masses) (a : ℝ) (W B d : E) :
    driftSpin M a W B d = (-1/3:ℝ) •
      ((5/2*a^2) • tangent M W (adjusted M a B d) d + (2*shift M W) • coefficient M a W d) := by
  rw [driftSpin,adjusted,tangent_add,bias]
  have he := tangent_scale M W d d (7/8*(Flyout.right M-Flyout.left M)*a) 1
  rw [one_smul,one_pow,mul_one] at he
  rw [he]
  module

def periodicSpin (M : Masses) (a ν θ : ℝ) (W B d : E) (t : ℝ) :=
  Average.oscillation a ν θ t • leading M W d + driftSpin M a W B d

lemma periodicSpin_bdd (M : Masses) (a ν θ : ℝ) (W B d : E) :
    Bdd (periodicSpin M a ν θ W B d) := by
  refine ⟨|a^2/ν| * 4*‖leading M W d‖+‖driftSpin M a W B d‖,?_⟩
  intro t
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (Average.bounded_oscillation _ _ _ _)
    (norm_nonneg _)) le_rfl

end Tidal.LongRange

end ThreeBody.Space
