module

public import Moor.Moment

@[expose] public section
noncomputable section
namespace Cove
open Set Filter Topology Brine Horizon Jetty Quay Moor Dune
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "hh" => (pc (1/2:ℝ))
variable {a b c h j k u M S t:ℝ} {e f:Stern.Edge} {X Y Z:Quay.Path}
variable {A B C F H P Q U V L R α β γ σ χ κ τ:ps} {n:ℕ}
structure Platform (X Y Z:Path) (e f:Stern.Edge) (j u t h:ℝ) : Prop where
  chart:Chart X Y e f j u t
  joined:Joined X Y Z
  term:Term Z e f u
  mild:Bare (tilt Z) 0
  rays:∃ A:ps, Ray A (2/3) h ∧ Read (radial Z) A ∧ Read Z.R (pc (1/2)*A^2)

def Reply (n:ℕ) (h j u:ℝ) (T H:ps) :=
  ∃ A B C P Q:ps,Ray A (2/3) h ∧ Ray B 1 j ∧ Ray C 1 u ∧ Shift n A B C P Q T H

namespace Platform
variable (obs:Platform X Y Z e f j u t h)
include obs
lemma shift (r:Erased (tide Z) n):
    Reply n h j u (row (tide Z) n) (row (twist (rate X Y) Z) n):=by
  have w:=obs.chart
  have l:=obs.term
  obtain ⟨B,u₁,br⟩:=w.drift_a
  obtain ⟨C,v,cr⟩:=w.drift_d
  obtain ⟨F,y,_⟩:=w.rate_c
  obtain ⟨A,ar,a,g⟩:=obs.rays
  obtain ⟨p,q,m⟩:=w.rate_basis
  obtain ⟨R,z⟩:=p.read
  have v₁:=front_read u₁ w.drift_b l.tilt
  have k₁:=front_read z q l.tilt
  have i₀:Station (drift X Y) (rate X Y) Z A B C _ F h j u:=
    ⟨ar,br,cr,a,v₁,rear_read v w.drift_b l.tilt,g,twist_read w.drift_c v.all v₁.all l.tilt,
      w.drift_b,l.lower,k₁.all,l.spin,l.top,twist_read y m k₁.all l.tilt⟩
  exact ⟨A,B,C,_,_,ar,br,cr,shifted i₀ (obs.joined.bent i₀.apart) obs.joined.toFrame.moves r⟩

lemma torque (i:n<3) :
    row (twist (rate X Y) Z) n=row (rate X Y).c n:=by
  obtain ⟨p,q,m⟩:=obs.chart.rate_basis
  obtain ⟨_,y⟩:=p.read
  obtain ⟨_,z,_⟩:=obs.chart.rate_c
  have r:=(obs.mild.right m).minus (obs.mild.right (front_read y q obs.term.tilt).all)
  have e: (twist (rate X Y) Z)=ᶠ[atTop]
      (fun s=>(rate X Y).c s+((rate X Y).d s*tilt Z s-front (rate X Y) Z s*tilt Z s)) :=
    Eventually.of_forall fun s=>by rw [twist,add_sub_assoc]
  have a:=z.add r.start
  rw [←row_congr a.all e.symm,row_add z.all r.all]
  suffices row (fun s=>(rate X Y).d s*tilt Z s-front (rate X Y) Z s*tilt Z s) n=0 by
    rw [this,add_zero]
  cases n with
  | zero => exact (row_base r.start).trans (sub_zero _)
  | succ n=>exact r.small (by omega) i
end Platform

end Cove
