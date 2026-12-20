module

public import Ephem.Angle
public import Ephem.Drift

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

def sine (p q u:ℝ) := cos u * p + sin u * q
def cosine (p q u:ℝ) := -sin u * p + cos u * q
def mean (p q u:ℝ) := u - sine p q u + p

lemma sine_le (p q u:ℝ) : |sine p q u| ≤ |p| + |q|:=by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg p) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg q) (abs_sin_le_one _))

lemma cosine_le (p q u:ℝ) : |cosine p q u| ≤ |p| + |q|:=by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg p) (abs_sin_le_one _))
    (mul_le_of_le_one_left (abs_nonneg q) (abs_cos_le_one _))

lemma fee (a:B.Arc f T t) (h:energyRoot M f t≤A) :
    |perturb driftQ M f t|+|perturb driftD M f t|≤(feeS B A+feeC B)/B.gap (f t)^3:=by
  rw [add_div]
  exact add_le_add (driftQ_bound a h) (driftD_bound a)

variable {θ:ℝ→ℝ}
theorem trackS (a:B.Arc f T t) (h:ClockPath M f T t θ)
    (k:∀ s∈Icc T t,energyRoot M f s≤A) :
    |firstLift M f t-sine (firstLift M f T) (secondLift M f T) (θ t)| ≤
      B.tail (feeS B A+feeC B) (f T):=by
  have ha:0≤A:=(state a).positive.le.trans (k t (right_mem_Icc.mpr a.time))
  have hn:=(add_pos (feeS_pos B ha) (feeC_pos B)).le
  have g:=a.transfer (m:=fun r=>Scattering.turn (firstLift M f r) (secondLift M f r) (θ t-θ r)) hn (by
    intro s hs
    exact ⟨_,(rotated a h hs).1,by rw [Real.norm_eq_abs]; exact (sine_le _ _ _).trans (fee (a.restrict hs) (k s hs))⟩)
  simpa only [Scattering.turn,sine,h.start,sub_zero,sub_self,cos_zero,sin_zero,one_mul,
    zero_mul,add_zero,smul_eq_mul,Real.norm_eq_abs] using g.trans
      (sub_le_self _ (B.cost_nonneg hn (f t)))

theorem trackC (a:B.Arc f T t) (h:ClockPath M f T t θ)
    (k:∀ s∈Icc T t,energyRoot M f s≤A) :
    |secondLift M f t-cosine (firstLift M f T) (secondLift M f T) (θ t)| ≤
      B.tail (feeS B A+feeC B) (f T):=by
  have ha:0≤A:=(state a).positive.le.trans (k t (right_mem_Icc.mpr a.time))
  have hn:=(add_pos (feeS_pos B ha) (feeC_pos B)).le
  have g:=a.transfer (m:=fun r=>Scattering.side (firstLift M f r) (secondLift M f r) (θ t-θ r)) hn (by
    intro s hs
    exact ⟨_,(rotated a h hs).2,by rw [Real.norm_eq_abs]; exact (cosine_le _ _ _).trans (fee (a.restrict hs) (k s hs))⟩)
  simpa only [Scattering.side,cosine,h.start,sub_zero,sub_self,cos_zero,sin_zero,neg_zero,
    one_mul,zero_mul,zero_add,smul_eq_mul,Real.norm_eq_abs] using g.trans
      (sub_le_self _ (B.cost_nonneg hn (f t)))

end Ephem
