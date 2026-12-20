module

public import Quay.Bend

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
variable {X Y:Path} {i j o l f' g' i' j':fn}
variable {U V:Mat}
/-- Relative position is divided by s² and velocity multiplied by s.
    P,Q are horizontal exterior terms divided by the first coordinate.
    R is t² times the Newtonian coefficient of radial attraction. -/
structure Pair (Z:Path) : Prop where
  apart : ∀ᶠ s in atTop,Z.x s≠0
  x : Flow Z.x (fun s=>Z.u s-2/3*Z.x s)
  y : Flow Z.y (fun s=>Z.v s-2/3*Z.y s)
  z : Flow Z.z (fun s=>Z.w s-2/3*Z.z s)
  u : Flow Z.u (fun s=>Z.u s/3-Z.R s*Z.x s+Z.x s*Z.P s/s^3)
  v : Flow Z.v (fun s=>Z.v s/3-Z.R s*Z.y s+Z.x s*Z.Q s/s^3)

def tilt (Z:Path) (s:ℝ) := Z.y s/Z.x s
def radial (Z:Path) (s:ℝ) := Z.u s/Z.x s
def ang (Z:Path) (s:ℝ) := Z.v s/Z.x s-radial Z s*tilt Z s
def tide (Z:Path) (s:ℝ) := Z.Q s-tilt Z s*Z.P s

variable {Z:Path}
lemma Pair.tilt (d:Pair Z) : Flow (Quay.tilt Z) (ang Z) := by
  refine (d.y.div d.x d.apart).congr ?_
  filter_upwards [d.apart] with s h
  unfold ang radial Quay.tilt;field_simp;ring

lemma Pair.radial (d:Pair Z) :
    Flow (Quay.radial Z) (fun s=>Quay.radial Z s-(Quay.radial Z s)^2-Z.R s+Z.P s/s^3) := by
  refine (d.u.div d.x d.apart).congr ?_
  filter_upwards [d.apart,eventually_gt_atTop (0:ℝ)] with s h a
  unfold Quay.radial;field_simp;ring

lemma Pair.ang (d:Pair Z) :
    Flow (Quay.ang Z) (fun s=>(1-2*Quay.radial Z s)*Quay.ang Z s+tide Z s/s^3) := by
  refine ((d.v.div d.x d.apart).sub (d.radial.mul d.tilt)).congr ?_
  filter_upwards [d.apart,eventually_gt_atTop (0:ℝ)] with s h a
  unfold tide Quay.ang Quay.radial Quay.tilt;field_simp;ring

end Quay
