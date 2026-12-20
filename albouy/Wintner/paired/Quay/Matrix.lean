module

public import Quay.Grid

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
structure Mat where
  a : fn
  b : fn
  c : fn
  d : fn

def drift (X Y:Path) : Mat :=
  ⟨left X Y X.u Y.u,right X Y X.u Y.u,left X Y X.v Y.v,right X Y X.v Y.v⟩
def rate (X Y:Path) : Mat :=
  ⟨left X Y X.P Y.P,right X Y X.P Y.P,left X Y X.Q Y.Q,right X Y X.Q Y.Q⟩

structure Moves (U V:Mat) : Prop where
  a : Flow U.a (fun s => U.a s-(U.a s*U.a s+U.b s*U.c s)+V.a s/s^3)
  b : Flow U.b (fun s => U.b s-(U.a s*U.b s+U.b s*U.d s)+V.b s/s^3)
  c : Flow U.c (fun s => U.c s-(U.c s*U.a s+U.d s*U.c s)+V.c s/s^3)
  d : Flow U.d (fun s => U.d s-(U.c s*U.b s+U.d s*U.d s)+V.d s/s^3)

lemma Frame.calc (d:Frame X Y)
    (a:Flow i (fun s=>i' s/s^3)) (b:Flow j (fun s=>j' s/s^3))
    (r:Apply X Y f g i j) (h:Smooth f) (k:Smooth g) (v:Apply X Y o l i' j') :
    let U:=drift X Y
    Flow f (fun s=>f s-(f s*U.a s+g s*U.c s)+o s/s^3) ∧
    Flow g (fun s=>g s-(f s*U.b s+g s*U.d s)+l s/s^3) := by
  let U:=drift X Y
  have y : Apply X Y U.a U.b X.u Y.u := d.apply _ _
  have z : Apply X Y U.c U.d X.v Y.v := d.apply _ _
  apply d.rule h k r a b
  · filter_upwards [v.1,y.1,z.1] with s u w t
    change (f s-(f s*U.a s+g s*U.c s)+o s/s^3)*X.x s+
      (g s-(f s*U.b s+g s*U.d s)+l s/s^3)*X.y s=_
    rw [←u,←w,←t];ring
  · filter_upwards [v.2,y.2,z.2] with s u w t
    change (f s-(f s*U.a s+g s*U.c s)+o s/s^3)*Y.x s+
      (g s-(f s*U.b s+g s*U.d s)+l s/s^3)*Y.y s=_
    rw [←u,←w,←t];ring

lemma Frame.moves (d:Frame X Y) : Moves (drift X Y) (rate X Y) := by
  have u:=d.first.u
  have v:=d.second.u
  have w:=d.first.v
  have z:=d.second.v
  have p:=d.calc u v (d.apply _ _) (d.left_smooth (smooth u) (smooth v))
    (d.right_smooth (smooth u) (smooth v)) (d.apply _ _)
  have q:=d.calc w z (d.apply _ _) (d.left_smooth (smooth w) (smooth z))
    (d.right_smooth (smooth w) (smooth z)) (d.apply _ _)
  exact ⟨p.1,p.2,q.1,q.2⟩

end Quay
