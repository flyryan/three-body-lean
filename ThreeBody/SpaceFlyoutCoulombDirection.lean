module

public import ThreeBody.SpaceFlyoutCoulombPeriapsis

/-! # The two exceptional angles and their first remaining torque coefficient -/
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
def projected (M : Masses) (a : ℝ) (B d : E) :=
  ⟪B,d⟫+7/8*(Flyout.right M-Flyout.left M)*a

def Balanced (M : Masses) (a : ℝ) (W B d : E) : Prop :=
  (moment d W = 0 ∧ moment d B = 0) ∨
    (⟪W,d⟫ = 0 ∧ projected M a B d = 0)

lemma parallel_or_right (hn : ¬Average.Oblique W d) :
    moment d W = 0 ∨ ⟪W,d⟫ = 0 := by
  by_cases h : moment d W = 0
  · exact Or.inl h
  exact Or.inr (by_contra fun hh => hn ⟨hh,h⟩)

lemma disappears (M : Masses) (a : ℝ) (hn : ¬Average.Oblique W d) :
    leading M W d = 0 ∧ coefficient M a W d = 0 := by
  rcases parallel_or_right hn with he|he <;> simp [leading,coefficient,he]

lemma perpendicular_moment (hd : ‖d‖ = 1) (hw : 0 < ‖W‖) (h : ⟪W,d⟫ = 0) :
    moment d W ≠ 0 := by
  have hh := Burrau.moment_norm d W
  rw [hd,real_inner_comm W d,h] at hh
  intro he
  rw [he,norm_zero] at hh
  nlinarith [sq_pos_of_pos hw]

lemma parallel_inner (hd : ‖d‖ = 1) (hw : 0 < ‖W‖) (h : moment d W = 0) :
    ⟪W,d⟫ ≠ 0 := fun he => perpendicular_moment hd hw he h

lemma drift_parallel (M : Masses) (a : ℝ) (B : E) (h : moment d W = 0) :
    driftSpin M a W B d =
    (-5/2*M.G*M.m₁*a^2*⟪W,d⟫/‖W‖^5) • moment d B := by
  have hh : moment d d = 0 := by ext i;fin_cases i <;> simp [moment] <;> ring
  rw [driftSpin_eq,tangent,adjusted,moment_add,Average.area_right,hh,h,
    (disappears M a (fun he => he.2 h)).2]
  simp only [smul_zero,add_zero,smul_smul]
  congr 1
  ring

lemma drift_right (M : Masses) (a : ℝ) (B : E) (hd : ‖d‖ = 1) (h : ⟪W,d⟫ = 0) :
    driftSpin M a W B d =
    (-5/2*M.G*M.m₁*a^2*projected M a B d/‖W‖^5) • moment d W := by
  rw [driftSpin_eq,tangent,adjusted,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hd,h,(disappears M a (fun he => he.1 h)).2]
  simp only [smul_zero,add_zero,zero_add,smul_smul,mul_zero,zero_mul,zero_div,
    zero_smul,sub_zero,projected]
  congr 1
  ring

lemma drift_zero (M : Masses) (B : E) (ha : 0 < a) (hw : 0 < ‖W‖) (hd : ‖d‖ = 1)
    (hn : ¬ Average.Oblique W d) :
    driftSpin M a W B d = 0 ↔ Balanced M a W B d := by
  rcases parallel_or_right hn with he|he
  · rw [drift_parallel M a B he]
    norm_num [smul_eq_zero,div_eq_zero_iff,hw.ne',ha.ne',M.grav.ne',M.h₁.ne',
      Balanced,he,parallel_inner hd hw he]
  rw [drift_right M a B hd he]
  norm_num [smul_eq_zero,div_eq_zero_iff,hw.ne',ha.ne',M.grav.ne',M.h₁.ne',
    Balanced,he,perpendicular_moment hd hw he]

end Tidal.LongRange

end ThreeBody.Space
