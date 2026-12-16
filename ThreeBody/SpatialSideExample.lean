module

public import ThreeBody.SpatialSideFive

/-! # The same lengths and side speeds, with opposite signed cross term -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

namespace Example

def points : Triple3 := (!₂[1,0,0],!₂[0,1,0],!₂[0,0,1])
def plus : Triple3 := (!₂[1,2,0],!₂[-1,0,1],!₂[1,-1,0])
def minus : Triple3 := (!₂[1,0,2],!₂[1,0,-1],!₂[-1,1,0])

lemma ordinary : Sundman.ordinary points := by
  apply (ordinary_edges _).mpr
  have aux {x : E} (h : ‖x‖^2 = 2) : x ≠ 0 := by
    intro e
    norm_num [e] at h
  refine ⟨aux ?_,aux ?_,aux ?_⟩ <;>
    norm_num [points,norm3]

structure Measured (p : Shape) (d : ℝ) : Prop where
  sa : p.a.s 0 = 2
  sb : p.b.s 0 = 2
  sc : p.c.s 0 = 2
  ha : p.a.h 0 = 0
  hb : p.b.h 0 = 0
  hc : p.c.h 0 = 0
  va : p.a.v 0 = 9
  vb : p.b.v 0 = 6
  vc : p.c.v 0 = 9
  skew : p.d 0 = d

lemma forward (H : MaximalFlight M points plus D f) : Measured (observed f) (-6) := by
  constructor <;>
    simp only [observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv] <;>
    norm_num [points,plus,a,b,c,norm3,dot3]

lemma reverse (H : MaximalFlight M points minus D f) : Measured (observed f) 6 := by
  constructor <;>
    simp only [observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv] <;>
    norm_num [points,minus,a,b,c,norm3,dot3]

end Example

end ThreeBody.Space.Sides
