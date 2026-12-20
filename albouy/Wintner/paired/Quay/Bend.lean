module

public import Quay.Roof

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
structure Turns (U:Mat) (f g:fn) : Prop where
  left : Flow f (fun s=>f s-2*(f s*U.a s+g s*U.c s))
  right : Flow g (fun s=>g s-2*(f s*U.b s+g s*U.d s))

lemma Plane.turns (d:Plane X Y) : Turns (drift X Y) (nx X Y) (ny X Y) := by
  have t:=d.toFrame
  have p:=smooth t.first.w
  have q:=smooth t.second.w
  have u : Apply X Y (wx X Y) (wy X Y) X.w Y.w := t.apply _ _
  have w:=t.calc t.first.w t.second.w u (t.left_smooth p q) (t.right_smooth p q) d.height
  have h:=t.roof.1
  have k:=t.roof.2
  have a:=t.moves
  constructor
  · refine ((w.1.sub (h.mul a.a)).sub (k.mul a.c)).congr ?_
    filter_upwards with s
    simp only [nx,ny]
    ring
  · refine ((w.2.sub (h.mul a.b)).sub (k.mul a.d)).congr ?_
    filter_upwards with s
    simp only [nx,ny]
    ring

lemma Frame.live (d:Frame X Y) :
    ∀ᶠ s in atTop,nx X Y s=0 → ny X Y s=0 →
     zx X Y s*X.u s+zy X Y s*X.v s=X.w s ∧
     zx X Y s*Y.u s+zy X Y s*Y.v s=Y.w s := by
  have w : Apply X Y (wx X Y) (wy X Y) X.w Y.w := d.apply _ _
  have p : Apply X Y (drift X Y).a (drift X Y).b X.u Y.u := d.apply _ _
  have q : Apply X Y (drift X Y).c (drift X Y).d X.v Y.v := d.apply _ _
  filter_upwards [w.1,w.2,p.1,p.2,q.1,q.2] with s w₁ w₂ p₁ p₂ q₁ q₂ e f
  unfold nx at e
  unfold ny at f
  rw [←w₁,←w₂,←p₁,←p₂,←q₁,←q₂]
  constructor
  · linear_combination -X.x s*e - X.y s*f
  · linear_combination -Y.x s*e - Y.y s*f

end Quay
