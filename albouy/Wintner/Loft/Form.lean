module

public import Pier.Weight

@[expose] public section
noncomputable section
namespace Loft
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam Pier
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

variable (d : Start P B N a k β γ) (e : Drift B N R S γ)

variable {c x y z h : ℝ}

structure Dot where
  u : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  j : ℝ → ℝ
  l : ℝ → ℝ
  o : ℝ → ℝ

def scalar (c : ℝ) (P B N : Block) (i l : Block → ℝ → ℝ) (t : ℝ) :=
  (i P t*l P t+i B t*l B t+c*(i N t*l N t))/t^2

def metric (c : ℝ) (P B N : Block) : Dot :=
  ⟨scalar c P B N Block.x Block.x,scalar c P B N Block.y Block.y,
   scalar c P B N Block.z Block.z,scalar c P B N Block.x Block.y,
   scalar c P B N Block.y Block.z,scalar c P B N Block.x Block.z⟩

def size (m : Dot) (b : ℝ) (t : ℝ) := m.u t*b + m.v t*(1-b)
def plus (m : Dot) (x y z : ℝ) (t : ℝ) :=
  size m (x^2) t + m.w t*z^2 + 2*m.o t*x*z + 2*(m.j t*x+m.l t*z)*y
def minus (m : Dot) (x y z : ℝ) (t : ℝ) := plus m x (-y) z t

def axis (U : Block) (x y z t : ℝ) := U.x t*x + U.y t*y + U.z t*z

lemma identity (m : x^2+y^2=1) (P B N : Block) (z t c : ℝ) :
    plus (metric c P B N) x y z t =
    ((axis P x y z t)^2+(axis B x y z t)^2+c*(axis N x y z t)^2)/t^2 := by
  simp only [plus,size,metric,scalar,axis]
  rw [show 1-x^2=y^2 by linarith]
  simp only [div_eq_mul_inv]
  ring

structure Ready (m : Dot) (a k : ℝ) (C : ps) : Prop where
  u : Head m.u ((ray a)^2)
  v : Head m.v ((ray k)^2)
  w : Head (fun t=>t*m.w t) 0
  j : Head (fun t=>t*m.j t) C
  l : Head (fun t=>t*m.l t) 0
  o : Head (fun t=>t*m.o t) (ray a)

def tilt (a k β γ : ℝ) := pc β * ray a + pc γ * ray k

end Loft
