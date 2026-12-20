module

public import Bravo.Snapshot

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
lemma gravity : gm system=162:=by norm_num [gm,system]

variable (g:Snapshot P Z)
include g

lemma Snapshot.binding : specific system P Z∈Icc (-12.722) (-12.721):=by
  have hr:=g.start
  have hv:=g.speed
  rw [specific,gravity]
  constructor
  · refine le_trans ?_ (sub_le_sub (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hv.1 2) (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr.1))
    norm_num
  have h:0<‖pair P‖:=lt_of_lt_of_le (by norm_num) hr.1
  exact le_trans (sub_le_sub (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hv.2 2) (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) h hr.2)) (by norm_num)

lemma Snapshot.center : corrected system P Z∈Icc (-12.721) (-12.7197):=by
  have h:=invert_bounds g.full (by norm_num)
  have j:=invert_bounds g.distB (by norm_num)
  have k:=invert_bounds g.distC (by norm_num)
  have f:=g.binding
  have a:right system=85/162:=by norm_num [right,system]
  have b:left system=77/162:=by norm_num [left,system]
  rw [corrected,potential_formula,a,b,show system.G*system.m₁=36 by norm_num [system]]
  unfold outer at h
  constructor <;> linarith only [f.1,f.2,h.1,h.2,j.1,j.2,k.1,k.2]

end Bravo
