module

public import Quay.Matrix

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
def zx (X Y:Path) := left X Y X.z Y.z
def zy (X Y:Path) := right X Y X.z Y.z
def wx (X Y:Path) := left X Y X.w Y.w
def wy (X Y:Path) := right X Y X.w Y.w
def nx (X Y:Path) (s:ℝ) :=
  wx X Y s-zx X Y s*(drift X Y).a s-zy X Y s*(drift X Y).c s
def ny (X Y:Path) (s:ℝ) :=
  wy X Y s-zx X Y s*(drift X Y).b s-zy X Y s*(drift X Y).d s

structure Plane (X Y:Path) : Prop extends Frame X Y where
  flat : Apply X Y (zx X Y) (zy X Y) X.z Y.z
  force : (∀ᶠ s in atTop,zx X Y s*X.P s+zy X Y s*X.Q s=X.R s) ∧
    (∀ᶠ s in atTop,zx X Y s*Y.P s+zy X Y s*Y.Q s=Y.R s)

lemma Frame.roof (d:Frame X Y) : Flow (zx X Y) (nx X Y) ∧ Flow (zy X Y) (ny X Y) := by
  have a:=d.first.z
  have b:=d.second.z
  have c : Apply X Y (zx X Y) (zy X Y) X.z Y.z := d.apply _ _
  have w : Apply X Y (wx X Y) (wy X Y) X.w Y.w := d.apply _ _
  have p : Apply X Y (drift X Y).a (drift X Y).b X.u Y.u := d.apply _ _
  have q : Apply X Y (drift X Y).c (drift X Y).d X.v Y.v := d.apply _ _
  refine d.rule (d.left_smooth (smooth a) (smooth b)) (d.right_smooth (smooth a) (smooth b)) c a b ?_ ?_
  · filter_upwards [c.1,w.1,p.1,q.1] with s j k u v
    rw [nx,ny,←j,←k,←u,←v];ring
  · filter_upwards [c.2,w.2,p.2,q.2] with s j k u v
    rw [nx,ny,←j,←k,←u,←v];ring

lemma Plane.height (d:Plane X Y) :
    Apply X Y (fun s=>zx X Y s*(rate X Y).a s+zy X Y s*(rate X Y).c s)
      (fun s=>zx X Y s*(rate X Y).b s+zy X Y s*(rate X Y).d s) X.R Y.R := by
  have p : Apply X Y (rate X Y).a (rate X Y).b X.P Y.P := d.toFrame.apply _ _
  have q : Apply X Y (rate X Y).c (rate X Y).d X.Q Y.Q := d.toFrame.apply _ _
  constructor
  · filter_upwards [d.force.1,p.1,q.1] with s j u v
    rw [←j,←u,←v];ring
  · filter_upwards [d.force.2,p.2,q.2] with s j u v
    rw [←j,←u,←v];ring

end Quay
