module

public import Ephem.Senses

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

/-- Coarse enough to be readable, fine enough to resolve the corrected
specific energy, sine and cosine at the same epoch. -/
structure Sample (P Z:Triple3) : Prop where
  start : ‖pair P‖∈Icc 0.8688553128 0.8688553130
  speed : ‖pair Z‖∈Icc 2.1040850470 2.1040850472
  radial : ⟪pair P,pair Z⟫∈Icc 1.7973294825 1.7973294827
  full : ‖awayA P‖∈Icc 33.233026806 33.233026807
  rate : ‖awayA Z‖∈Icc 2.32769 2.32770
  rise : ⟪awayA P,awayA Z⟫∈Icc 77.3555 77.3556
  distB : ‖sideAB P‖∈Icc 33.150479858 33.150479859
  distC : ‖sideAC P‖∈Icc 33.303954581 33.303954582

set_option maxHeartbeats 1200000 in
lemma start_box (hp:‖P-pos₀‖≤1/10^14):
    ‖pair P‖∈Icc 0.8688553128 0.8688553130:=by
  apply sqrt_read (offsets hp).1
  · norm_num
  all_goals rw [Space.norm3];norm_num [pair,pos₀,realize,Search.point,fine,PiLp.sub_apply]

set_option maxHeartbeats 1200000 in
lemma speed_box (hp:‖Z-vel₀‖≤1/10^14):
    ‖pair Z‖∈Icc 2.1040850470 2.1040850472:=by
  apply sqrt_read (offsets hp).1
  · norm_num
  all_goals rw [Space.norm3];norm_num [pair,vel₀,realize,Search.point,fine,PiLp.sub_apply]

set_option maxHeartbeats 1600000 in
lemma radial_box (hp:‖P-pos₀‖≤1/10^14) (hz:‖Z-vel₀‖≤1/10^14):
    ⟪pair P,pair Z⟫∈Icc 1.7973294825 1.7973294827:=by
  apply dot_read (offsets hp).1 (offsets hz).1 (c:=4)
  · linarith only [(start_box hp).2,(speed_box hz).2]
  all_goals rw [Space.dot3];norm_num [pair,vel₀,pos₀,realize,Search.point,fine,PiLp.sub_apply]

end Ephem
