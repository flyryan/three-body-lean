module

public import Ephem.Dates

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
def at67 := realize finalBox.q
def v67 := realize finalBox.v
def outer := Flyout.offset system
lemma errors (hz: ‖P-Q‖≤d) :
    ‖pair P-pair Q‖≤2*d ∧ ‖outer P-outer Q‖≤4*d ∧
    ‖sideAB P-sideAB Q‖≤2*d ∧ ‖sideAC P-sideAC Q‖≤2*d:=by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff,max_le_iff] at hz
  have p:=shift hz.2.2 hz.2.1
  refine ⟨p,?_,shift hz.2.1 hz.1,shift hz.2.2 hz.1⟩
  have y:=shift hz.1 hz.2.1
  have v:0≤d:=(norm_nonneg _).trans hz.1
  unfold outer Flyout.offset
  rw [sub_sub_sub_comm,←smul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (right_pos system).le,
    show right system=85/162 by norm_num [right,system]]
  unfold pair
  linarith only [p,y,v]

structure Snapshot (P Z:Triple3) : Prop where
  start : ‖pair P‖∈Icc 12.5530 12.5535
  speed : ‖pair Z‖∈Icc 0.6056 0.6061
  radial : ⟪pair P,pair Z⟫∈Icc (-7.3526) (-7.3468)
  full : ‖outer P‖∈Icc 57.7715 57.7724
  rate : ‖outer Z‖∈Icc 4.9485 4.9494
  rise : ⟪outer P,outer Z⟫∈Icc 285.87 285.93
  distB : ‖sideAB P‖∈Icc 61.6587 61.6592
  distC : ‖sideAC P‖∈Icc 54.6987 54.6992

set_option maxHeartbeats 1200000 in
lemma start67 (hp:‖P-at67‖≤1/10000):
    ‖pair P‖∈Icc 12.5530 12.5535:=by
  apply sqrt_read (errors hp).1
  · norm_num
  all_goals rw [Space.norm3];norm_num [pair,at67,realize,Search.point,finalBox,PiLp.sub_apply]

set_option maxHeartbeats 1200000 in
lemma speed67 (hp:‖Z-v67‖≤1/10000):
    ‖pair Z‖∈Icc 0.6056 0.6061:=by
  apply sqrt_read (errors hp).1
  · norm_num
  all_goals rw [Space.norm3];norm_num [pair,v67,realize,Search.point,finalBox,PiLp.sub_apply]

set_option maxHeartbeats 1600000 in
lemma radial67 (hp:‖P-at67‖≤1/10000) (hz:‖Z-v67‖≤1/10000):
    ⟪pair P,pair Z⟫∈Icc (-7.3526) (-7.3468):=by
  apply dot_read (errors hp).1 (errors hz).1 (c:=14)
  · linarith only [(start67 hp).2,(speed67 hz).2]
  all_goals rw [Space.dot3];norm_num [pair,v67,at67,realize,Search.point,finalBox,PiLp.sub_apply]

end Bravo
