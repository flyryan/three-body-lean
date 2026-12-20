module

public import Bravo.Pass

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
variable (g:Snapshot P Z)
include g

lemma Snapshot.settings :
    Settings outbound P Z 6 9070 25.30 25.58 5.1 0.7921 0.0066:=by
  have d : 9070/outbound.gap P^3≤0.0688:=
    le_trans (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (pow_le_pow_left₀ (by norm_num) g.gap 3)) (by norm_num)
  refine ⟨g.check,g.cost,?_,?_,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · linarith only [g.center.2,d]
  · linarith only [g.center.1,d]
  all_goals rw [gravity];norm_num

lemma Snapshot.paid :
    outbound.tail (2*feeS outbound 5.1+feeC outbound) P≤0.064 ∧
    outbound.tail (feeS outbound 5.1+feeC outbound) P≤0.041:=by
  have a:=feeS_pos outbound (A:=5.1) (by norm_num)
  have b:=feeC_pos outbound
  constructor
  · apply le_trans (g.tail (by positivity))
    rw [feeS,feeC,constants.1,gravity]
    norm_num [outbound,system]
  apply le_trans (g.tail (by positivity))
  rw [feeS,feeC,constants.1,gravity]
  norm_num [outbound,system]

lemma Snapshot.energy : Scattering.root (gm system) (pair P) (pair Z)^2∈
    Icc 25.442 25.444:=by
  have e:BoundState (gm system) (pair P) (pair Z):=by
    have h:=g.binding.2
    rw [specific] at h
    refine ⟨gm_pos _,lt_of_lt_of_le (by norm_num) g.start.1,?_⟩
    rw [mul_div_assoc]
    linarith only [h]
  rw [e.sq,mul_div_assoc]
  have h:=g.binding
  rw [specific] at h
  constructor <;> linarith only [h.1,h.2]

lemma Snapshot.inputs :
    eccS (gm system) (pair P) (pair Z)∈Icc (-0.22894) (-0.22874) ∧
    eccC (gm system) (pair P) (pair Z)∈Icc (-0.97168) (-0.97144):=by
  have p:=g.energy
  have q:0≤Scattering.root (gm system) (pair P) (pair Z):=Real.sqrt_nonneg _
  have j:=le_of_sq_le_sq (le_trans
    (show (5.044:ℝ)^2≤25.442 by norm_num) p.1) q
  have u:=le_of_sq_le_sq (p.2.trans
    (show (25.444:ℝ)≤5.04421^2 by norm_num)) (by norm_num)
  have v:=neg_le_neg g.radial.1
  have w:=neg_le_neg g.radial.2
  have r:=mul_le_mul u v (le_trans (by norm_num) w) (by norm_num)
  have s:=mul_le_mul j w (by norm_num) q
  have m:=mul_le_mul p.1 g.start.1 (by norm_num) (sq_nonneg _)
  have n:=mul_le_mul p.2 g.start.2 (norm_nonneg _) (by norm_num)
  have y:=gravity
  rw [y] at r s m n
  rw [eccS,eccC,y]
  exact ⟨⟨by linarith only [r],by linarith only [s]⟩,
    ⟨by linarith only [n],by linarith only [m]⟩⟩

end Bravo
