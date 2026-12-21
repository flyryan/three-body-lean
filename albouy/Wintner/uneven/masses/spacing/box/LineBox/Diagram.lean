module

public import LineBox.Low
public import LineBox.Residual

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

structure Diagram where
  μ : Vec Ball
  X : Vec Ball
  l : Ball

namespace Diagram
def P (d : Diagram) (t : Ball) := minorP d.μ d.X (rayBox 1 t)
def J (d : Diagram) (t : Ball) := minorJ d.μ d.X (rayBox 1 t)
def G (d : Diagram) (t : Ball) := minorG d.μ d.X d.l (rayBox 1 t)
def pitch0 (d : Diagram) (t : Ball) := (-count 4)*d.J t/d.P t
def half (d : Diagram) (t : Ball) :=
  away (d.J t) && halfReject (compact d.μ d.X d.l (1/count 2) t 0)
def flat (d : Diagram) (t : Ball) :=
  away (d.P t) && zeroReject (compact d.μ d.X d.l 0 t (d.pitch0 t))
def ends (d : Diagram) :=
  away (minorP d.μ d.X (rayBox 0 1)) && away (minorG d.μ d.X d.l (rayBox 0 1))
end Diagram

structure Describes (d : Diagram) (m : Vec ℝ) (x y l : ℝ) : Prop where
  masses : Matches d.μ m
  grid : Matches d.X (sites x y)
  ordered : StrictMono (sites x y)
  shift : Covers d.l l

namespace Describes
variable {d : Diagram} {m : Vec ℝ} {x y l t : ℝ} {p : Ball}

lemma first (h : Describes d m x y l) : Maps d.P (quad m (sites x y) 1) :=
  fun {_ _} g=>h.masses.first h.grid h.ordered (pairedRay Covers.one g)

lemma second (h : Describes d m x y l) (g : Covers p t) :
    Covers (d.J p) (knot (sites x y) (EqualStep.shape 1 t) (pair m (sites x y))) :=
  h.masses.second h.grid h.ordered (pairedRay Covers.one g)

lemma third (h : Describes d m x y l) : Maps d.G (cub m (sites x y) l 1) :=
  fun {_ _} g=>h.masses.third h.grid h.ordered h.shift (pairedRay Covers.one g)

lemma half (h : Describes d m x y l) (g : Covers p t) (ok : d.half p=true) :
    tiltedTest m x y l t := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
  have w:=transport h.masses h.grid h.ordered h.shift (Covers.one.div cover2) g Covers.zero
  exact ⟨(h.second g).nonzero a,w.tilt b⟩

lemma flat (h : Describes d m x y l) (g : Covers p t) (ok : d.flat p=true) :
    flatTest m x y l t := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
  have r : Covers (d.pitch0 p) (lowPitch m x y t) :=
    (cover4.opp.mul (h.second g)).div (h.first g)
  have w:=transport h.masses h.grid h.ordered h.shift Covers.zero g r
  exact ⟨(h.first g).nonzero a,w.flat b⟩

lemma ends (h : Describes d m x y l) (ok : d.ends=true) :
    quad m (sites x y) 0 1 ≠ 0 ∧ cub m (sites x y) l 0 1 ≠ 0 := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
  have t:=pairedRay Covers.zero Covers.one
  exact ⟨(h.masses.first h.grid h.ordered t).nonzero a,
    (h.masses.third h.grid h.ordered h.shift t).nonzero b⟩
end Describes

end LineBox
