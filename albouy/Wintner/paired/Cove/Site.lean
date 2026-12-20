module

public import Cove.Gains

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
structure Site (X Y Z:Path) (e f:Stern.Edge) (j u t h a b M:ℝ) (γ:ps):Prop
    extends Platform X Y Z e f j u t h where
  one:Safe e
  two:Safe f
  axis:γ≠0
  width:Weight γ (2*h/3)
  joint:Triple (tide Z) (T₀ e+T₀ f) (T₁ a b γ e+T₁ a b γ f) (T₂ a b γ e+T₂ a b γ f)
  col₁:Pillar X e (H₂ a b M γ e f)
  col₂:Pillar Y f (H₂ a b M γ f e)

namespace Site
variable (p:Site X Y Z e f j u t h a b M γ)
include p

lemma next (z:T₀ e+T₀ f=0): T₁ a b γ e+T₁ a b γ f=0:=by
  have l:Erased (tide Z) 1:=Erased.one ((row_base p.joint.start).trans z)
  obtain ⟨A,B,C,P,Q,r,s,y,d⟩:=p.shift l
  have i:row (twist (rate X Y) Z) 1=0:=
    (p.torque (by decide:1<3)).trans (bending p.chart p.col₁ p.col₂).1
  exact p.joint.next.symm.trans (d.rigidity r s y (by decide) i)

lemma group (k₁:j=u) (k₂:t=0) :
    Weight (row (twist (rate X Y) Z) 2) (4*h/3-5*j):=by
  subst u t
  have d:=p.chart
  have l:=Weight.side_line d.first
  have r:=Weight.side_line d.second
  have i:=Weight.E₂_line d.first p.one p.width a b
  have w:=Weight.E₂_line d.second p.two p.width a b
  have p₁:Weight (H₂ a b M γ e f) (4*h/3-4*j):=
    ((i.scale _).add (w.scale _)).opposite
  have p₂:Weight (H₂ a b M γ f e) (4*h/3-4*j):=
    ((w.scale _).add (i.scale _)).opposite
  have x:=Weight.linear j
  have y:Weight (factor e f j j) (j+j):=(x.scale _).prod x
  rw [p.torque (by decide:2<3)]
  apply Weight.left (h:=4*h/3-4*j+j) _ y (factor_nonzero d.apart j j) (by ring)
  rw [(bending d p.col₁ p.col₂).2]
  exact (p₁.prod r).sub (l.mul p₂ (by ring))

lemma last (z:T₀ e+T₀ f=0) (k₁:j=u) (k₂:t=0) (d:h≠j) :
    cc (T₂ a b γ e+T₂ a b γ f)=0:=by
  subst u t
  have l:Erased (tide Z) 1:=Erased.one ((row_base p.joint.start).trans z)
  have m:=l.add (p.joint.next.trans (p.next z))
  obtain ⟨A,B,C,P,Q,r,s,y,v⟩:=p.shift m
  rw [p.joint.last] at v
  have g₁:=Weight.T₂_line p.chart.first p.one p.width a b
  have g₂:=Weight.T₂_line p.chart.second p.two p.width a b
  exact v.test r s y d (g₁.add g₂) (p.group rfl rfl) (.inl ⟨rfl,rfl⟩)
end Site

end Cove
