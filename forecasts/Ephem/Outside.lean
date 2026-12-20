module

public import Ephem.Sample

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

set_option maxHeartbeats 1600000 in
lemma full_box (hp:‖P-pos₀‖≤1/10^14):
    ‖awayA P‖∈Icc 33.233026806 33.233026807:=by
  apply sqrt_read (offsets hp).2.1
  · norm_num
  all_goals rw [Space.norm3];norm_num [awayA,Flyout.offset,pair,right,masses,pos₀,realize,Search.point,fine,PiLp.sub_apply,PiLp.smul_apply]

set_option maxHeartbeats 1600000 in
lemma rate_box (hp:‖Z-vel₀‖≤1/10^14):
    ‖awayA Z‖∈Icc 2.32769 2.32770:=by
  apply sqrt_read (offsets hp).2.1
  · norm_num
  all_goals rw [Space.norm3];norm_num [awayA,Flyout.offset,pair,right,masses,vel₀,realize,Search.point,fine,PiLp.sub_apply,PiLp.smul_apply]

set_option maxHeartbeats 1800000 in
lemma rise_box (hp:‖P-pos₀‖≤1/10^14) (hz:‖Z-vel₀‖≤1/10^14):
    ⟪awayA P,awayA Z⟫∈Icc 77.3555 77.3556:=by
  apply dot_read (offsets hp).2.1 (offsets hz).2.1 (c:=40)
  · linarith only [(full_box hp).2,(rate_box hz).2]
  all_goals rw [Space.dot3];norm_num [awayA,Flyout.offset,pair,right,masses,vel₀,pos₀,realize,Search.point,fine,PiLp.sub_apply,PiLp.smul_apply]

set_option maxHeartbeats 2000000 in
lemma sample_box (hp:‖P-pos₀‖≤1/10^14) (hz:‖Z-vel₀‖≤1/10^14):Sample P Z:=by
  refine ⟨start_box hp,speed_box hz,radial_box hp hz,full_box hp,rate_box hz,rise_box hp hz,?_,?_⟩
  · apply sqrt_read (offsets hp).2.2.1
    · norm_num
    all_goals rw [Space.norm3];norm_num [sideAB,pos₀,realize,Search.point,fine,PiLp.sub_apply]
  apply sqrt_read (offsets hp).2.2.2
  · norm_num
  all_goals rw [Space.norm3];norm_num [sideAC,pos₀,realize,Search.point,fine,PiLp.sub_apply]

end Ephem
