module

public import ThreeBody.SpaceFlyoutCoulombThresholds

/-! # The borderline coefficient identifies the mass of the outsider -/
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

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)

lemma signature_pos (M : Masses) : 0 < signature M := by
  have h := gm_pos M
  have k := inner_pos M
  unfold signature
  positivity

lemma signature_eq (M : Masses) :
    signature M = (9/2*M.G)^2 * ((M.m₂*M.m₃)^3 / (M.m₂+M.m₃)) := by
  have h := add_pos M.h₂ M.h₃
  unfold signature innerMass gm
  field_simp

lemma mass_ratio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (b*c)^3/(b+c) = (c*a)^3/(c+a) ↔ a = b := by
  rw [div_eq_div_iff (by positivity : b+c ≠ 0) (by positivity : c+a ≠ 0)]
  constructor
  · intro he
    have hs : 0 < c^3*(a*b*(a+b)+c*(a^2+a*b+b^2)) := by positivity
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-b)*(c^3*(a*b*(a+b)+c*(a^2+a*b+b^2))) = 0 by
      linarith only [he])).resolve_right hs.ne'
  rintro rfl
  ring

lemma signature_cycle (M : Masses) : signature M = signature (masses M) ↔ M.m₁ = M.m₂ := by
  rw [signature_eq,signature_eq]
  change (9/2*M.G)^2 * _ = (9/2*M.G)^2 * _ ↔ _
  rw [mul_right_inj' (sq_pos_of_pos (mul_pos (by norm_num : (0:ℝ) < 9/2) M.grav)).ne']
  exact mass_ratio M.h₁ M.h₂ M.h₃

lemma signature_twice (M : Masses) :
    signature M = signature (masses (masses M)) ↔ M.m₁ = M.m₃ := by
  exact eq_comm.trans ((signature_cycle (masses (masses M))).trans eq_comm)

lemma marker_twice (M : Masses) :
    marker M = marker (masses (masses M)) ↔ M.m₁ = M.m₃ := by
  exact eq_comm.trans ((marker_cycle (masses (masses M))).trans eq_comm)

lemma read_sigma (M : Masses) (hw : 0 < ‖W‖) :
    (outerMass M*‖W‖^2) * (outerMass M*(shift M W*‖W‖^2))^2 = marker M := by
  rw [shift,marker]
  field_simp

end Inertia

end Tidal.LongRange

end ThreeBody.Space
