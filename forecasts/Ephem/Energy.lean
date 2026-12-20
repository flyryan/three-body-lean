module

public import Ephem.Shares

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

/-- A bound on the drift of the corrected energy, expressed with only
data at the initial snapshot. U bounds the outer velocity. -/
structure Cost (B:Bounds M) (P Z:Triple3) (U J:ℝ) : Prop where
  speed : ‖Flyout.offset M Z‖+(M.G*M.total/B.v)/B.gap P ≤ U
  floor : B.v ≤ U
  work : U*(M.G*M.m₁)*B.L^2 ≤ B.v*J

variable {J:ℝ}
lemma Cost.pos (g:Cost B P Z U J) : 0 < U:=B.pace.trans_le g.floor

lemma Cost.enough (g:Cost B P Z U J) : (M.G*M.m₁)*B.L^2 ≤ J:=by
  apply le_of_mul_le_mul_left _ B.pace
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    g.floor (mul_pos M.grav M.h₁).le) (sq_nonneg _)).trans g.work

lemma Cost.reserve (g:Cost B P Z U J) : 0 < J:=
  (mul_pos (mul_pos M.grav M.h₁) (sq_pos_of_pos B.length)).trans_le g.enough

lemma Cost.outer (g:Cost B (f T) (deriv f T) U J) (a:B.Arc f T t):
    ‖Flyout.offset M (deriv f t)‖ ≤ U:=by
  have h:=abs_le.mp ((abs_norm_sub_norm_le _ _).trans (outer_drift a))
  linarith only [h.2,g.speed]

lemma Cost.slope (g:Cost B (f T) (deriv f T) U J) (a:B.Arc f T t):
    ‖-(M.G*M.m₁)*⟪Flyout.offset M (deriv f t),recoil M (f t)⟫‖ ≤ 3*B.v*J/B.gap (f t)^4:=by
  have q:=mul_pos M.grav M.h₁
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos q]
  have r:=mul_le_mul (g.outer a) (recoil_le (zone a)) (norm_nonneg _) g.pos.le
  apply (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans r) q.le).trans
  rw [←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [g.work]) (by positivity)

lemma Cost.correction (g:Cost B (f T) (deriv f T) U J) (a:B.Arc f T t):
    |corrected M (f t) (deriv f t)-corrected M (f T) (deriv f T)| ≤
      J/B.gap (f T)^3-J/B.gap (f t)^3:=by
  rw [←Real.norm_eq_abs]
  apply displacement (m:=fun s=>corrected M (f s) (deriv f s))
    (g₀:=fun s=>J/B.gap (f s)^3) a.time
  intro s hs
  obtain ⟨d,hd,h⟩:=decrement (i:=3) (by norm_num) (a.restrict hs) g.reserve.le
  norm_num at h
  exact ⟨_,_,corrected_rate (a.zone s hs) (a.velocity s hs) (a.force s hs),
    hd,(g.slope (a.restrict hs)).trans h⟩

/-- The bound is cubic in the initial gap, independent of elapsed time. -/
theorem Cost.stable (g:Cost B (f T) (deriv f T) U J) (a:B.Arc f T t):
    |specific M (f t) (deriv f t)-corrected M (f T) (deriv f T)| ≤ J/B.gap (f T)^3:=by
  have h: |specific M (f t) (deriv f t)-corrected M (f t) (deriv f t)| ≤ J/B.gap (f t)^3:=by
    have u:=mul_pos M.grav M.h₁
    rw [corrected,sub_sub_cancel,abs_mul,abs_of_pos u]
    apply (mul_le_mul_of_nonneg_left (potential_le (zone a)) u.le).trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right g.enough (pow_nonneg (zone a).outer.le _)
  exact (abs_sub_le _ (corrected M (f t) (deriv f t)) _).trans (by
    linarith only [h,g.correction a])

end Ephem
