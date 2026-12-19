module

public import Loft.Prepare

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

def sweep (m : Dot) (x y z t : ℝ) := adj (plus m x y z t) (minus m x y z t)
def pureSize (m : Dot) (l t : ℝ) := adj (size m l t) (size m l t)

include r in
lemma variation (x y z : ℝ) :
    Head (fun t=>t*(plus m x y z t - size m (x^2) t))
      (2*(ray a*pc x*pc z+F*pc x*pc y)) := by
  have w := (((r.w.mul (head_const (z^2))).add
      ((((head_const 2).mul r.o).mul (head_const x)).mul (head_const z))).add
      (((head_const 2).mul ((r.j.mul (head_const x)).add (r.l.mul
        (head_const z)))).mul (head_const y)))
  simp only [zero_mul,add_zero,zero_add,map_ofNat] at w
  rw [show 2*(ray a*pc x*pc z+F*pc x*pc y)=
    2*ray a*pc x*pc z+2*(F*pc x)*pc y by ring]
  refine w.congr (Eventually.of_forall fun t=>?_ )
  simp only [plus]
  ring

include r j
lemma plus_head (y z : ℝ) : Head (plus m x y z) (poly g) := by
  have w := (drop (f:=fun t=>plus m x y z t-size m (x^2) t)
    (variation r x y z)).add j
  simpa only [sub_add_cancel,zero_add] using w

lemma sweep_head (y z : ℝ) : Head (sweep m x y z) (invr g^5) :=
  weight (plus_head r j y z) (plus_head r j (-y) z)

lemma sweep_change (y z : ℝ) :
    Head (fun t=>t*(sweep m x y z t - pureSize m (x^2) t))
      (-5*(ray a*pc x*pc z)*invr g^7) := by
  apply Pier.change (plus_head r j y z) (plus_head r j (-y) z) j (variation r x y z)
  simpa only [map_neg,mul_neg,←sub_eq_add_neg] using variation r x (-y) z

end Loft
