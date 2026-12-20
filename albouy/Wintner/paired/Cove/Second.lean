module

public import Cove.First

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
open Stern
lemma Site.central (r:Site X Y Z e f j j 0 h a b M γ)
    (d:Fan M S j j 0 e f) (l:Room S e f) (v:e.r=S)
    (g:cc γ≠0) (a₀:0<a) (b₀:0<b) (k:h≠j) (zero:Read (rate X Y).c 0):
    Balanced a b e f:=by
  have s:=d.diagram.1
  have p:=Reed.path_eq d.one
  have w:=p.trans (Reed.path_eq d.two).symm
  have q:=r.one
  unfold Safe at q
  rw [p] at q
  obtain ⟨A,x,y,z⟩:=r.rays
  have u:=Reed.cancel r.chart r.joined r.term q x y z zero k
  have m:=moment_of_weight d.one.toGood s u
  have n:=sum_zero m s w d.one d.two
  have f₂:=skew r.one r.two d.one.toGood s g a₀ b₀ m (r.last n rfl rfl k)
  have r₁:=incidence d.one.toGood d.two.toGood s (v.symm ▸ l) d.live m f₂
  exact balance d l w r.one r.axis r₁ (r.next n)

lemma cube_gain {d c:ℝ} (w:0<d) (v:α^3=line d c):Weight (α^2) (2*(c/d)/3):=by
  have r:=congrArg cc v
  rw [map_pow,Reed.cc_line] at r
  have y:=congrArg dc v
  rw [Reed.dc_cube,Reed.dc_line] at y
  have k:cc α≠0:=by intro j; rw [j] at r;linarith
  rw [Weight,Reed.dc_square,map_pow,←r,←y]
  field_simp

end Cove
