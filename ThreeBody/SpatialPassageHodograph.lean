module

public import ThreeBody.SpatialPassagePositive

/-! # What one constant speed requires of the eccentricity vector -/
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
variable {X Y : ℝ → E}

lemma triple (w x y : E) :
    moment w (moment x y) = ⟪w,y⟫ • x - ⟪w,x⟫ • y := by
  ext i
  fin_cases i <;> simp [dot3,moment] <;> ring

variable (g : Comparison M f X Y W T)
include g

lemma along_tangent (hk : k ≠ 0) (h : fixedNorm Y W k) (t : ℝ) :
    ⟪W,Y t⟫ + k*(‖Y t‖^2 - gm M / ‖X t‖) = 0 := by
  have hd := ((hasDerivAt_const t W).inner ℝ (g.law.velocity t)).add
    (((g.law.force t).inner ℝ (g.law.velocity t)).const_mul k)
  simp only [Pi.add_def,(fixed_iff g hk).mp h,inner_zero_left,add_zero] at hd
  have he := hd.unique (hasDerivAt_const t (0:ℝ))
  rw [pull,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at he
  have hp := g.law.clear t
  field_simp at he ⊢
  linarith only [he]

theorem hodograph (hk : k ≠ 0) (h : fixedNorm Y W k) (t : ℝ) :
    moment W (moment (X t) (Y t)) =
      (-k*gm M) • RadialPhase.vector (gm M) (X t) (Y t) := by
  have ha := (fixed_iff g hk).mp h t
  rw [real_inner_comm (X t) (Y t)] at ha
  have hm := gm_pos M
  rw [triple,eq_neg_of_add_eq_zero_left ha,
    eq_neg_of_add_eq_zero_left (along_tangent g hk h t),RadialPhase.vector]
  ext i
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  have hp := g.law.clear t
  field_simp
  ring

end Tidal.Passage

end ThreeBody.Space
