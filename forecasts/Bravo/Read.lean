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
set_option maxHeartbeats 1600000 in
lemma full67 (hp:‖P-at67‖≤1/10000):
    ‖outer P‖∈Icc 57.7715 57.7724:=by
  apply sqrt_read (errors hp).2.1
  · norm_num
  all_goals rw [Space.norm3];norm_num [outer,Flyout.offset,pair,right,system,at67,realize,Search.point,finalBox,PiLp.sub_apply,PiLp.smul_apply]

set_option maxHeartbeats 1600000 in
lemma rate67 (hp:‖Z-v67‖≤1/10000):
    ‖outer Z‖∈Icc 4.9485 4.9494:=by
  apply sqrt_read (errors hp).2.1
  · norm_num
  all_goals rw [Space.norm3];norm_num [outer,Flyout.offset,pair,right,system,v67,realize,Search.point,finalBox,PiLp.sub_apply,PiLp.smul_apply]

set_option maxHeartbeats 1800000 in
lemma rise67 (hp:‖P-at67‖≤1/10000) (hz:‖Z-v67‖≤1/10000):
    ⟪outer P,outer Z⟫∈Icc 285.87 285.93:=by
  apply dot_read (errors hp).2.1 (errors hz).2.1 (c:=63)
  · linarith only [(full67 hp).2,(rate67 hz).2]
  all_goals rw [Space.dot3];norm_num [outer,Flyout.offset,pair,right,system,v67,at67,realize,Search.point,finalBox,PiLp.sub_apply,PiLp.smul_apply]

set_option maxHeartbeats 2000000 in
lemma snapshot (hp:‖P-at67‖≤1/10000) (hz:‖Z-v67‖≤1/10000):Snapshot P Z:=by
  refine ⟨start67 hp,speed67 hz,radial67 hp hz,full67 hp,rate67 hz,rise67 hp hz,?_,?_⟩
  · apply sqrt_read (errors hp).2.2.1
    · norm_num
    all_goals rw [Space.norm3];norm_num [sideAB,at67,realize,Search.point,finalBox,PiLp.sub_apply]
  apply sqrt_read (errors hp).2.2.2
  · norm_num
  all_goals rw [Space.norm3];norm_num [sideAC,at67,realize,Search.point,finalBox,PiLp.sub_apply]

end Bravo
