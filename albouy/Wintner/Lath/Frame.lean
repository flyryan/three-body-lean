module

public import Loft.Finish

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

def coeff (m T V : Label → ℝ) := link m T V / link m T T

lemma dot_mid (e : ∑ i,m i*T i=0) (V : Label → ℝ) :
    link m T (level m V)=link m T V := by
  simp only [link,level,mul_sub,sum_sub_distrib,←sum_mul,e,zero_mul,sub_zero]

lemma left (q : link m X Y=0) (p : 0<link m X X) (v : Comb X Y W r s)
    (e : ∑ i,m i*X i=0) : coeff m X W=r := by
  rw [coeff,Loom.expand v m X e 0,q,mul_zero,add_zero,mul_div_cancel_right₀ _ p.ne']

lemma right (q : link m X Y=0) (p : 0<link m Y Y) (v : Comb X Y W r s)
    (e : ∑ i,m i*Y i=0) : coeff m Y W=s := by
  rw [coeff,Loom.expand v m Y e 0,link_comm m Y X,q,mul_zero,zero_add,mul_div_cancel_right₀ _ p.ne']

structure Frame (m X Y Z : Label→ℝ) (L : Grid Label) : Prop extends Spot m X Y L where
  stray : ¬L.Holds Z
  zeroZ : ∑ i,m i*Z i=0
  xz : link m X Z=0
  yz : link m Y Z=0

namespace Frame
variable (p : Frame m X Y Z L)
include p

lemma positiveZ : 0<link m Z Z := by
  apply link_pos p.mass
  by_contra! v
  exact p.stray (by intro i; simp [Grid.err,v])

lemma lose (e : L.Holds T) : link m Z T=0 := by
  obtain ⟨r,s,v⟩ := p.hX.join p.hY e p.base
  rw [Loom.expand v m Z p.zeroZ 0,link_comm m Z X,link_comm m Z Y,p.xz,p.yz,
    mul_zero,mul_zero,add_zero]

lemma lacks (e : L.Holds T) : coeff m Z T=0 := by rw [coeff,p.lose e,zero_div]

end Frame

end Lath
