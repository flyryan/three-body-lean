module

public import Lath.Leading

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

variable (p : Frame m (site m u x) (site m u y) Z L)
include p

lemma positionX : proj m A₁ x u=1 ∧ proj m B₁ x u=0 ∧ proj m Z x u=0 := by
  refine ⟨?_,?_,?_⟩
  · rw [proj,coeff,←dot_mid p.zeroX,div_self p.positiveX.ne']
  · rw [proj,coeff,←dot_mid p.zeroY,link_comm,p.normal,zero_div]
  rw [proj,coeff,←dot_mid p.zeroZ,link_comm,p.xz,zero_div]

lemma positionY : proj m A₁ y u=0 ∧ proj m B₁ y u=1 ∧ proj m Z y u=0 := by
  have yz := p.yz
  have X := dot_mid p.zeroX (angle u y)
  have Y := dot_mid p.zeroY (angle u y)
  have K := dot_mid p.zeroZ (angle u y)
  rw [link_comm] at yz
  refine ⟨?_,?_,?_⟩
  · rw [proj,coeff,←X,p.normal,zero_div]
  · rw [proj,coeff,←Y,div_self p.positiveY.ne']
  rw [proj,coeff,←K,yz,zero_div]

omit p in
lemma axis (e : ∑ i,m i*T i=0) (d : Comb (angle u x) (angle u y) W r s) :
    coeff m T W=r*proj m T x u+s*proj m T y u := by
  rw [coeff,Loom.expand d m T e 0,proj,proj,coeff,coeff,add_div,mul_div_assoc,mul_div_assoc]

lemma chargeX (v : Wake.Deck m u b L x y z k a) :
    proj m A₁ x (force m u)=a ∧ proj m B₁ x (force m u)=0 ∧ proj m Z x (force m u)=0 := by
  obtain ⟨i,j,h⟩ := positionX p
  unfold proj
  rw [axis p.zeroX v.first,axis p.zeroY v.first,axis p.zeroZ v.first]
  simp [i,j,h]

lemma chargeY (v : Wake.Deck m u b L x y z k a) :
    proj m A₁ y (force m u)=0 ∧ proj m B₁ y (force m u)=k ∧ proj m Z y (force m u)=0 := by
  obtain ⟨i,j,h⟩ := positionY p
  unfold proj
  rw [axis p.zeroX v.rate,axis p.zeroY v.rate,axis p.zeroZ v.rate]
  simp [i,j,h]

end Lath

