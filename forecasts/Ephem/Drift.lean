module

public import Ephem.Arc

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

def feeS (B:Bounds M) (A:ℝ) :=
  B.work/(2*gm M/B.L)+(A/gm M)*(2*(M.G*M.m₁)*B.L^2)
def feeC (B:Bounds M) :=
  (2*B.L/gm M)*B.work

lemma feeS_pos (B:Bounds M) (ha:0≤A) : 0<feeS B A:=by
  have p:=gm_pos M
  have q:=B.length
  have r:=B.work_pos
  have u:=M.grav
  have v:=M.h₁
  unfold feeS
  positivity

lemma feeC_pos (B:Bounds M) : 0<feeC B:=
  mul_pos (div_pos (mul_pos (by norm_num) B.length) (gm_pos M)) B.work_pos

lemma oriented (g:B.Zone P) :
    |⟪pair P,Bounds.field M P⟫| ≤ 2*(M.G*M.m₁)*B.L^2/B.gap P^3:=by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left g.tide (norm_nonneg _)).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg g.outer.le _)
  have h:=mul_pos M.grav M.h₁
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) g.small 2) h.le]

lemma driftQ_bound (a:B.Arc f T t) (h:energyRoot M f t ≤ A):
    |perturb driftQ M f t| ≤ feeS B A/B.gap (f t)^3:=by
  have k:=gm_pos M
  have j:=(state a).positive
  have hi:=le_trans j.le h
  have e:= (zone a).work_le (negative a)
  have p:=(state a).frame.bounds.2.2.1
  have u:=div_pos (mul_pos (show (0:ℝ)<2 by norm_num) k) B.length
  have z (x y:ℝ): x/y/y=x/(y*y):=by ring
  rw [perturb,driftQ,driftK,z,feeS,add_div]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_div,abs_neg,abs_of_pos (mul_pos j j),←sq]
    rw [div_right_comm B.work]
    exact (mul_le_of_le_one_right (by positivity) p).trans
      (div_le_div₀ ((abs_nonneg _).trans e) e u (root_floor a))
  · rw [abs_mul,abs_div,abs_of_pos j,abs_of_pos k,mul_div_assoc (A/gm M) _ _]
    exact mul_le_mul (div_le_div_of_nonneg_right h k.le) (oriented (zone a))
      (abs_nonneg _) (div_nonneg hi k.le)

lemma driftD_bound (a:B.Arc f T t):
    |perturb driftD M f t| ≤ feeC B/B.gap (f t)^3:=by
  have k:=gm_pos M
  have j:=(state a).positive
  have e:=(zone a).work_le (negative a)
  have u: perturb driftD M f t =
      (2*‖innerPos f t‖/gm M)*⟪innerVel f t,external M f t⟫:=by
    rw [perturb,driftD,driftK]
    field_simp
  rw [u,abs_mul,abs_of_pos (div_pos (mul_pos (by norm_num) (state a).pos) k),
    feeC,mul_div_assoc (2*B.L/gm M) _ _]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (zone a).small (by norm_num)) k.le)
    e (abs_nonneg _) (div_nonneg (mul_nonneg (by norm_num) B.length.le) k.le)

end Ephem
