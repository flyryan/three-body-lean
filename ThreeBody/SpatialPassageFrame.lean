module

public import ThreeBody.SpatialPassageCriterion

/-! # The three mutually perpendicular directions required for convergence -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Scattering (Binary Quantified)
variable {X Y : ℝ → E}

lemma determinant (x y w : E) :
    ⟪moment x y,w⟫^2 =
      ‖x‖^2 * ‖y‖^2 * ‖w‖^2 + 2*⟪x,y⟫*⟪y,w⟫*⟪x,w⟫ -
      (‖x‖^2*⟪y,w⟫^2 + ‖y‖^2*⟪x,w⟫^2 + ‖w‖^2*⟪x,y⟫^2) := by
  simp [dot3,norm3,moment]
  ring

lemma independent (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hw : 0 < ‖w‖)
    (hxy : ⟪x,y⟫ = 0) (hyw : ⟪y,w⟫ = 0) (hxw : ⟪x,w⟫ = 0) :
    ⟪moment x y,w⟫ ≠ 0 := by
  intro hh
  have h := determinant x y w
  rw [hxy,hyw,hxw,hh] at h
  have hp := mul_pos (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy)) (sq_pos_of_pos hw)
  linarith only [h,hp]

theorem perpendicular_frame (g : Comparison M f X Y W T) (h : Circle X W) (t : ℝ) :
    ⟪moment W (X t),Y t⟫ ≠ 0 := by
  have hh : 0 < ‖Y t‖ := by
    have hp := div_pos (gm_pos M) (g.law.clear t)
    rw [←balance g h t] at hp
    exact norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp hp))
  exact independent g.leaving (g.law.clear t) hh (h.2 t)
    (orthogonal g h t) (normal_speed g h t)

lemma horizontal (hx : x 2 = 0) (hy : y 2 = 0) (hw : w 2 = 0) :
    ⟪moment x y,w⟫ = 0 := by
  simp [moment,dot3,hx,hy,hw]

end Tidal.Passage

end ThreeBody.Space
