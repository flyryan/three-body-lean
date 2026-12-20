module

public import Jetty.Derives
public import Stern.Diagram

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
/-- Macroscopic column, position divided by t, velocity, acceleration multiplied by t². -/
structure Path where
  x : fn
  y : fn
  z : fn
  u : fn
  v : fn
  w : fn
  P : fn
  Q : fn
  R : fn

structure Drive (X:Path) : Prop where
  x : Flow X.x (fun s=>X.u s-X.x s)
  y : Flow X.y (fun s=>X.v s-X.y s)
  z : Flow X.z (fun s=>X.w s-X.z s)
  u : Flow X.u (fun s=>X.P s/s^3)
  v : Flow X.v (fun s=>X.Q s/s^3)
  w : Flow X.w (fun s=>X.R s/s^3)

def Smooth (f:fn) := ∃ g,Flow f g
lemma smooth (d:Flow f g) : Smooth f := ⟨_,d⟩
lemma Smooth.mul (d:Smooth f) (e:Smooth g) : Smooth (fun s=>f s*g s) := by
  obtain ⟨_,a⟩:=d;obtain ⟨_,b⟩:=e;exact smooth (a.mul b)
lemma Smooth.sub (d:Smooth f) (e:Smooth g) : Smooth (fun s=>f s-g s) := by
  obtain ⟨_,a⟩:=d;obtain ⟨_,b⟩:=e;exact smooth (a.sub b)
lemma Smooth.div (d:Smooth f) (e:Smooth g) (n:∀ᶠ s in atTop,g s≠0) : Smooth (fun s=>f s/g s) := by
  obtain ⟨_,a⟩:=d;obtain ⟨_,b⟩:=e;exact smooth (a.div b n)

variable (X Y : Path)

def det (s:ℝ) := X.x s*Y.y s-X.y s*Y.x s
def left (f g:fn) (s:ℝ) := (f s*Y.y s-X.y s*g s)/det X Y s
def right (f g:fn) (s:ℝ) := (X.x s*g s-f s*Y.x s)/det X Y s

structure Frame : Prop where
  first : Drive X
  second : Drive Y
  valid : ∀ᶠ s in atTop,det X Y s≠0

def Apply (f g i j:fn) : Prop :=
  (∀ᶠ s in atTop,f s*X.x s+g s*X.y s=i s) ∧
  (∀ᶠ s in atTop,f s*Y.x s+g s*Y.y s=j s)

end Quay
