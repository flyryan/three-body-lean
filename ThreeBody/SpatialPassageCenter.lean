module

public import ThreeBody.SpatialPassageConstants

/-! # A test for one speed limit at one phase of the binary -/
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
/-- In the velocity diagram the translated circle must be centered on
the axis parallel to the orbital normal through the origin. -/
def centered (M : Masses) (W x y : E) (k : ℝ) : Prop :=
  moment W (moment x y) = (-k*gm M) • RadialPhase.vector (gm M) x y

lemma nonradial (hx : 0 < ‖x‖) (hk : k ≠ 0) (h : centered M W x y k) :
    moment x y ≠ 0 := by
  intro hz
  have ha := RadialPhase.vector_norm (gm_pos M) hx y
  have hb : moment W 0 = 0 := by ext i;fin_cases i <;> simp [moment]
  rw [centered,hz,hb] at h
  have he := (smul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hk) (gm_pos M).ne')
  rw [he,hz] at ha
  norm_num at ha

lemma along_radius (hx : 0 < ‖x‖) (hk : k ≠ 0) (h : centered M W x y k) :
    ⟪W,x⟫ + k*⟪y,x⟫ = 0 := by
  have hn := nonradial hx hk h
  have ho : ⟪x,moment x y⟫ = 0 := by simp [moment,dot3];ring
  have hh := congrArg (moment x) h
  rw [triple,ho,zero_smul,zero_sub,Average.area_right,RadialPhase.vector,
    distribute,Average.area_right,diagonal,smul_zero,zero_sub,
    Average.area_right,smul_neg,smul_smul,neg_inj] at hh
  have hm := (gm_pos M).ne'
  have hc := (smul_eq_zero.mp (show
      (⟪x,W⟫ - -k*gm M*(⟪x,y⟫/gm M)) • moment x y = 0 by
        rw [sub_smul,hh,sub_self])).resolve_right hn
  rw [real_inner_comm x W,real_inner_comm x y]
  field_simp at hc
  linarith only [hc]

/-- A test at a single phase of the comparison orbit for one speed
limit. The weights are +mC/(mB+mC) for AB and −mB/(mB+mC) for AC. -/
theorem one_limit_iff {X Y : ℝ → E} (g : Comparison M f X Y W T) (hk : k ≠ 0)
    (i : Side) (hs : ∀ V, vector i V = Flyout.offset M V + k • pair V) :
    speedLimit f i ↔ centered M W (X 0) (Y 0) k := by
  rw [speed_test g k i hs]
  refine ⟨fun h => hodograph g hk h 0,fun h => (fixed_iff g hk).mpr (fun t => ?_)⟩
  apply along_radius (g.law.clear t) hk
  rw [centered,same_moment g,same_eccentricity g]
  exact h

end Tidal.Passage

end ThreeBody.Space
