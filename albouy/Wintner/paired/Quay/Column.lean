module

public import Quay.Deduce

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
open Stern
variable {e₁ e₂:Edge} {M S J U₀ W:ℝ}
def Light (f:fn) := ∃ A, Read f A ∧ Mild A

structure Column (X:Path) (e:Edge) : Prop where
  x : Read X.x (line e.a e.x)
  y : Read X.y (line e.b e.y)
  u : Read X.u (pc e.a)
  v : Read X.v (pc e.b)
  p : All X.P
  q : Light X.Q

def orient (e f:Edge) := e.a*f.b-e.b*f.a
def factor (e f:Edge) (j u:ℝ) := pc (orient e f)*line 1 j*line 1 u

structure Chart (X Y:Path) (e f:Edge) (j u v:ℝ) : Prop where
  left : Column X e
  right : Column Y f
  first : Stretch j u v e
  second : Stretch j u v f
  apart : orient e f≠0

structure Term (Z:Path) (e f:Edge) (u:ℝ) : Prop where
  tilt : Read (Quay.tilt Z) 0
  radius : ∃ A x,Ray A (2/3) x ∧ Read (radial Z) A ∧ Read Z.R (pc (1/2)*A^2)
  spin : All (fun s=>s^3*ang Z s)
  lower : All Z.P
  top : Read (tide Z) (line 1 u*
    (load e.path e.weight e.a e.x +load f.path f.weight f.a f.x))

lemma factor_nonzero (d:orient e₁ e₂≠0) (j u:ℝ) : PowerSeries.constantCoeff (factor e₁ e₂ j u)≠0 := by
  simpa [factor,line] using d

lemma Chart.det_read (r:Chart X Y e₁ e₂ J U₀ W) :
    Read (det X Y) (factor e₁ e₂ J U₀) := by
  have b : line e₁.a e₁.x*line e₂.b e₂.y-line e₁.b e₁.y*line e₂.a e₂.x=
      factor e₁ e₂ J U₀:=by
    simp only [factor,orient,line,r.first.shift,r.first.side,r.second.shift,r.second.side,
      map_add,map_mul,map_one,map_sub];ring
  rw [←b]
  exact (r.left.x.mul r.right.y).sub (r.left.y.mul r.right.x)

lemma Chart.valid (r:Chart X Y e₁ e₂ J U₀ W) : ∀ᶠ s in atTop,det X Y s≠0 :=
  r.det_read.lim.eventually_ne (factor_nonzero r.apart J U₀)

lemma Chart.solve_left (r:Chart X Y e₁ e₂ J U₀ W) (a:Read f A) (b:Read g B) :
    ∃ C,Read (Quay.left X Y f g) C ∧ factor e₁ e₂ J U₀*C=A*line e₂.b e₂.y-line e₁.b e₁.y*B := by
  refine solve r.det_read (factor_nonzero r.apart _ _) ((a.mul r.right.y).sub (r.left.y.mul b)) ?_
  filter_upwards [r.valid] with s h
  rw [Quay.left];field_simp

lemma Chart.solve_right (r:Chart X Y e₁ e₂ J U₀ W) (a:Read f A) (b:Read g B) :
    ∃ C,Read (Quay.right X Y f g) C ∧ factor e₁ e₂ J U₀*C=line e₁.a e₁.x*B-A*line e₂.a e₂.x := by
  refine solve r.det_read (factor_nonzero r.apart _ _) ((r.left.x.mul b).sub (a.mul r.right.x)) ?_
  filter_upwards [r.valid] with s h
  rw [Quay.right];field_simp

end Quay
