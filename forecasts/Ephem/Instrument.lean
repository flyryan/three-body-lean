module

public import Ephem.Launch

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

open Seven (masses)
open Search (realize point)

variable (g:Sample P Z)
include g

lemma Sample.settings :
    Settings outgoing P Z (5/2) 4.416 16.289425 16.289941 4.1 7.305105 0.000174:=by
  have d : 4.416/outgoing.gap P^3≤0.0001275:=
    le_trans (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (pow_le_pow_left₀ (by norm_num) g.gap 3)) (by norm_num)
  refine ⟨g.check,g.cost,?_,?_,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · linarith only [g.center.2,d]
  · linarith only [g.center.1,d]
  all_goals rw [gm_first];norm_num

lemma Sample.paid :
    outgoing.tail (2*feeS outgoing 4.1+feeC outgoing) P≤0.0027 ∧
    outgoing.tail (feeS outgoing 4.1+feeC outgoing) P≤0.0017:=by
  have a:=feeS_pos outgoing (A:=4.1) (by norm_num)
  have b:=feeC_pos outgoing
  constructor
  · apply le_trans (g.tail (by positivity))
    rw [feeS,feeC,constants.1,gm_first]
    norm_num [outgoing,masses]
  apply le_trans (g.tail (by positivity))
  rw [feeS,feeC,constants.1,gm_first]
  norm_num [outgoing,masses]

lemma Sample.energy : Scattering.root (gm masses) (pair P) (pair Z)^2∈
    Icc 16.28973918 16.28973922:=by
  have e:BoundState (gm masses) (pair P) (pair Z):=by
    have h:=g.binding.2
    rw [specific] at h
    refine ⟨gm_pos _,lt_of_lt_of_le (by norm_num) g.start.1,?_⟩
    rw [mul_div_assoc]
    linarith only [h]
  rw [e.sq,mul_div_assoc]
  have h:=g.binding
  rw [specific] at h
  constructor <;> linarith only [h.1,h.2]

lemma Sample.inputs :
    eccS (gm masses) (pair P) (pair Z)∈Icc 0.8060133 0.8060135 ∧
    eccC (gm masses) (pair P) (pair Z)∈Icc (-0.5726031) (-0.5726028):=by
  have p:=g.energy
  have q:0≤Scattering.root (gm masses) (pair P) (pair Z):=Real.sqrt_nonneg _
  have j:=le_of_sq_le_sq (le_trans
    (show (4.0360549:ℝ)^2≤16.28973918 by norm_num) p.1) q
  have u:=le_of_sq_le_sq (p.2.trans
    (show (16.28973922:ℝ)≤4.036055^2 by norm_num)) (by norm_num)
  have r:=mul_le_mul j g.radial.1 (by norm_num) q
  have s:=mul_le_mul u g.radial.2 (le_trans (by norm_num) g.radial.1) (by norm_num)
  have m:=mul_le_mul p.1 g.start.1 (by norm_num) (sq_nonneg _)
  have n:=mul_le_mul p.2 g.start.2 (norm_nonneg _) (by norm_num)
  have y:=gm_first
  rw [y] at r s m n
  rw [eccS,eccC,y]
  exact ⟨⟨by linarith only [r],by linarith only [s]⟩,
    ⟨by linarith only [n],by linarith only [m]⟩⟩

end Ephem
