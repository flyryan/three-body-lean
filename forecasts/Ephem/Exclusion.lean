module

public import Ephem.Triangles
public import Ephem.Scale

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
open Seven (masses initial)
open Newton.Family (Box9)
open Newton.Radix (Ledger release)
open Newton.Burrau (terminal)
open Newton.Pythagoras

structure Obstruction (M:Masses) (f:ℝ→Triple3) (t r z:ℝ):Prop where
  high : 9/16<r
  ecc : ∀ u≥t,r≤eccentricitySq M (f u) (deriv f u)
  small : z<1/8
  upper : ∀ q>z,∀ᶠ u in atTop,factor M (f u) (deriv f u)<q

theorem obstruction (g:Profile M f T a b c)
    (he:r=1-2*a*b^2/(gm M)^2) (hz:s=b*c/gm M)
    (hx:9/16<r) (hv:s<1/8): Obstruction M f T r s:=by
  refine ⟨hx,fun t w=>he ▸ g.lower w,hv,?_⟩
  intro q hq
  obtain ⟨W,hw,hW⟩:=g.leaving
  have hb:0≤b:=(norm_nonneg _).trans (g.turn T le_rfl)
  have hq':b*c<q*gm M:=(div_lt_iff₀ (gm_pos M)).1 (hz ▸ hq)
  have k:=lt_of_le_of_lt (mul_le_mul_of_nonneg_left hW hb) hq'
  filter_upwards [eventually_ge_atTop T,((hw.norm.const_mul b).eventually (gt_mem_nhds k))] with t ht p
  exact (div_lt_iff₀ (gm_pos M)).2 ((mul_le_mul_of_nonneg_right
    (g.turn t ht) (norm_nonneg _)).trans_lt p)

theorem burrau (cert:Ledger release terminal)
    (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0) :
    ∃! f,Witness masses (1/2500) Q V f ∧ Obstruction masses f 72 (1751/1800) (7/60):=by
  obtain ⟨f,⟨hw,h⟩,hu⟩:=first cert hp hv
  obtain ⟨_,_,hw'⟩:=first_box cert hp hv
  refine ⟨f,⟨hw,obstruction h ?_ ?_ ?_ ?_⟩,fun _ k=>(hw' _ k.1).trans (hw' _ hw).symm⟩ <;>
    norm_num [gm,masses]

theorem other (cert:Route firstBox finalBox) (hp:Perturbed Q V) :
    ∃! f,Witness system (1/1000) Q V f ∧
      Obstruction system f 67 (104129/104976) (517/6480):=by
  obtain ⟨f,⟨hw,h⟩,hu⟩:=second cert hp
  obtain ⟨_,_,hw'⟩:=second_box cert hp
  refine ⟨f,⟨hw,obstruction h ?_ ?_ ?_ ?_⟩,fun _ k=>(hw' _ k.1).trans (hw' _ hw).symm⟩ <;>
    norm_num [gm,system]

end Ephem
