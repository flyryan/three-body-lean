module

public import Quay.Pair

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
variable {Z:Path}
def front (U:Mat) (Z:Path) (s:ℝ) := U.a s+U.b s*tilt Z s
def rear (U:Mat) (Z:Path) (s:ℝ) := U.d s-U.b s*tilt Z s
def twist (U:Mat) (Z:Path) (s:ℝ) :=
  U.c s+U.d s*tilt Z s-front U Z s*tilt Z s

lemma Moves.front_rule (d:Moves U V) (z:Pair Z) : Flow (front U Z)
    (fun s=>front U Z s-(front U Z s)^2+front V Z s/s^3-
      U.b s*(twist U Z s-ang Z s)) := by
  refine (d.a.add (d.b.mul z.tilt)).congr ?_
  filter_upwards with s
  simp only [twist,front];ring

lemma Moves.twist_rule (d:Moves U V) (z:Pair Z) : Flow (twist U Z)
    (fun s=>(1-front U Z s-rear U Z s)*twist U Z s+twist V Z s/s^3+
      (rear U Z s-front U Z s)*ang Z s) := by
  refine ((d.c.add (d.d.mul z.tilt)).sub ((d.front_rule z).mul z.tilt)).congr ?_
  filter_upwards with s
  simp only [twist,front,rear];ring

structure Joined (X Y Z:Path) : Prop extends Plane X Y where
  inner : Pair Z
  height : ∀ᶠ s in atTop,zx X Y s*Z.x s+zy X Y s*Z.y s=Z.z s
  vertical : Flow Z.w (fun s=>Z.w s/3-Z.R s*Z.z s+
    Z.x s*(zx X Y s*Z.P s+zy X Y s*Z.Q s)/s^3)
  moves : ∀ᶠ s in atTop, ¬(zx X Y s*X.u s+zy X Y s*X.v s=X.w s ∧
    zx X Y s*Y.u s+zy X Y s*Y.v s=Y.w s ∧
    zx X Y s*Z.u s+zy X Y s*Z.v s=Z.w s)

lemma Joined.speed (d:Joined X Y Z) : ∀ᶠ s in atTop,
    nx X Y s*Z.x s + ny X Y s*Z.y s + zx X Y s*Z.u s+zy X Y s*Z.v s=Z.w s := by
  have r:=d.toFrame.roof
  have m:=d.inner
  have u:=((r.1.mul m.x).add (r.2.mul m.y)).unique m.z d.height
  filter_upwards [u,d.height] with s h g
  linear_combination h+2/3*g

lemma Joined.nonzero (d:Joined X Y Z) :
    ∀ᶠ s in atTop, ¬(nx X Y s=0 ∧ ny X Y s=0) := by
  filter_upwards [d.speed,d.toFrame.live,d.moves] with s a b c p
  obtain ⟨j,k⟩:=p
  obtain ⟨e,f⟩:=b j k
  apply c;refine ⟨e,f,?_⟩
  simpa only [j,k,zero_mul,zero_add] using a

end Quay
