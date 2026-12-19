module

public import Loft.Sides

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

variable {m : Dot} {u v : ℝ → ℝ}
variable (r : Ready m a k F) (j : Head (size m (x^2)) (poly g))

def piece (m : Dot) (c x y z t : ℝ) :=
  c*(m.j t*x+m.l t*z)*sweep m x y z t

def takeOut (m : Dot) (c x b t : ℝ) :=
  c*x*(m.j t*pureSize m b t)

lemma shift (m : Dot) (x y z t : ℝ)
    (p : 0<plus m x y z t) (q : 0<minus m x y z t) :
    -((rr (plus m x y z t))^3 - (rr (minus m x y z t))^3)/2 =
    3*y*(m.j t*x+m.l t*z)*sweep m x y z t := by
  rw [paired p q,sweep,adj]
  simp only [minus,plus]
  ring

include r j
lemma piece_head (c y z : ℝ) :
    Head (fun t=>t*piece m c x y z t) (pc (c*x)*(F*invr g^5)) := by
  have w := (head_const c).mul ((((r.j.mul (head_const x)).add
    (r.l.mul (head_const z)))).mul (sweep_head r j y z))
  simp only [zero_mul,add_zero] at w
  rw [map_mul,show (pc c*pc x)*(F*invr g ^5)=pc c*(F*pc x*invr g^5) by ring]
  apply w.congr
  filter_upwards with t
  simp only [piece]
  ring

lemma delta (b : Head (fun t=>t^2*m.l t) (pc β)) (s : F=pc β*ray a)
    (c y z : ℝ) :
    Head (fun t=>t^2*(piece m c x y z t - takeOut m c x (x^2) t))
      (pc (c*z)*(pc β * (invr g^5-5*pc (x^2)*((ray a)^2*invr g^7)))) := by
  have w := (head_const c).mul
    ((((r.j.mul (head_const x)).mul (sweep_change r j y z))).add
      ((b.mul (head_const z)).mul (sweep_head r j y z)))
  rw [s] at w
  rw [map_mul,_root_.map_pow,show (pc c*pc z)*(pc β*(invr g^5-5*pc x^2*
    ((ray a)^2*invr g^7)))=pc c*(pc β*ray a*pc x*(-5*(ray a*pc x*pc z)*invr g^7)+
      pc β*pc z*invr g^5) by ring]
  apply w.congr
  filter_upwards with t
  simp only [piece,takeOut]
  ring

end Loft
