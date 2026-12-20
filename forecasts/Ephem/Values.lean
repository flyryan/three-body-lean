module

public import Ephem.Sample
public import Ephem.Estimate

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

lemma potential_formula (M:Masses) (P:Triple3):
    potential M P =
      (‖sideAB P‖⁻¹-‖Flyout.offset M P‖⁻¹)/right M+
      (‖sideAC P‖⁻¹-‖Flyout.offset M P‖⁻¹)/left M:=by
  have h:=right_pos M
  have k:=left_pos M
  have a:‖Scattering.center M P‖=‖Flyout.offset M P‖:=norm_neg _
  rw [potential,remValue,remValue,defect,defect,
    show Scattering.center M P + -right M • pair P=sideAB P from arc_left _ _,
    show Scattering.center M P + left M • pair P=sideAC P from arc_right _ _,
    a,real_inner_smul_right,real_inner_smul_right]
  field_simp
  ring

lemma gm_first : gm masses=9:=by norm_num [gm,masses]

variable (g:Sample P Z)
include g

lemma Sample.binding : specific masses P Z∈Icc (-8.14486961) (-8.14486959):=by
  have hr:=g.start
  have hv:=g.speed
  rw [specific,gm_first]
  constructor
  · refine le_trans ?_ (sub_le_sub (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hv.1 2) (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr.1))
    norm_num
  have h:0<‖pair P‖:=lt_of_lt_of_le (by norm_num) hr.1
  exact le_trans (sub_le_sub (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hv.2 2) (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) h hr.2)) (by norm_num)

omit g in
lemma invert_bounds {y:ℝ} (e:y∈Icc a b) (p:0 < a):y⁻¹∈Icc b⁻¹ a⁻¹ :=
  ⟨by simpa only [one_div] using one_div_le_one_div_of_le (p.trans_le e.1) e.2,
    by simpa only [one_div] using one_div_le_one_div_of_le p e.1⟩

lemma Sample.center : corrected masses P Z∈Icc (-8.144842) (-8.144841):=by
  have h:=invert_bounds g.full (by norm_num)
  have j:=invert_bounds g.distB (by norm_num)
  have k:=invert_bounds g.distC (by norm_num)
  have f:=g.binding
  have a:right masses=5/9:=by norm_num [right,masses]
  have b:left masses=4/9:=by norm_num [left,masses]
  rw [corrected,potential_formula,a,b,show masses.G*masses.m₁=3 by norm_num [masses]]
  unfold awayA at h
  constructor <;> linarith only [f.1,f.2,h.1,h.2,j.1,j.2,k.1,k.2]

end Ephem
