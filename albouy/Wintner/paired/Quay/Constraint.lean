module

public import Quay.View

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
lemma Joined.constraint (d:Joined X Y Z) :
    ∀ᶠ s in atTop, nx X Y s*(Z.u s-((drift X Y).a s*Z.x s+(drift X Y).b s*Z.y s))+
      ny X Y s*(Z.v s-((drift X Y).c s*Z.x s+(drift X Y).d s*Z.y s))=0 := by
  have r:=d.toFrame.roof
  have m:=d.inner
  have a:=d.toPlane.turns
  have e:=((((a.left.mul m.x).add (a.right.mul m.y)).add
    (r.1.mul m.u)).add (r.2.mul m.v)).unique d.vertical d.speed
  filter_upwards [e,d.speed,d.height] with s h g k
  linear_combination h/2-g/6+(Z.R s/2)*k

def Link (U:Mat) (Z:Path) (f g:fn) :=
  ∀ᶠ s in atTop, (radial Z s-front U Z s)*(f s+g s*tilt Z s)=
    g s*(twist U Z s-ang Z s)

lemma Joined.link (d:Joined X Y Z) : Link (drift X Y) Z (nx X Y) (ny X Y) := by
  filter_upwards [d.constraint,d.inner.apart] with s a b
  simp only [radial,twist,front,ang,tilt]
  field_simp
  linear_combination Z.x s*a

def Gap (U:Mat) (Z:Path) := ∀ᶠ s in atTop,radial Z s≠front U Z s
def bend (Z:Path) (f g:fn) (s:ℝ) := f s/g s+tilt Z s

structure Bent (U:Mat) (Z:Path) (f g:fn) : Prop extends Turns U f g where
  pair : Pair Z
  live : ∀ᶠ s in atTop,g s≠0
  agree : ∀ᶠ s in atTop,
    twist U Z s=ang Z s+(radial Z s-front U Z s)*bend Z f g s

lemma Joined.bent (d:Joined X Y Z) (q:Gap (drift X Y) Z) :
    Bent (drift X Y) Z (nx X Y) (ny X Y) := by
  have n : ∀ᶠ s in atTop,ny X Y s≠0 := by
    filter_upwards [d.link,d.nonzero,q] with s a b c r
    rw [r,zero_mul,add_zero,zero_mul] at a
    exact b ⟨(mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr c),r⟩
  refine ⟨d.toPlane.turns,d.inner,n,?_⟩
  filter_upwards [d.link,n] with s a b
  unfold bend;field_simp
  linear_combination -a

end Quay
