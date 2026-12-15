module

public import ThreeBody.SpaceFlyoutWaveAxes

/-! # Building a single checked field for all derivative tests -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
structure Rates where
  force : Jet
  component : Axis → Jet

namespace Rates
variable {C : Config} {g : Exterior} {v : Rates}

def init (C : Config) (g : Exterior) : Rates :=
  let U := g.posRate C
  let iV := Jet.mul C Jet.i (g.velRate C)
  let a := (U + iV + Jet.mul C Jet.i Jet.left).cut
  let d := (U - iV - Jet.mul C Jet.i Jet.right).cut
  let j := g.work C
  let r := Exterior.range C
  let t := g.pace C
  ⟨g.torque C,fun
    | .turn => Jet.i
    | .work => j
    | .left => a
    | .right => d
    | .barLeft => a.bar
    | .barRight => d.bar
    | .range => r
    | .pace => t⟩

def build (C : Config) : Option Rates := (Exterior.construct C).map (init C)

structure Valid (v : Rates) (C : Config) (x : State) (b : ℝ) : Prop where
  force : v.force.Holds C x b (x.torque:ℂ)
  component : ∀ i, (v.component i).Holds C x b (Axis.rate x i)

lemma init_ok (h : g.Valid C x b) (hx : Region x p b) (hp : C.speed.Allows p) :
    (init C g).Valid C x b := by
  have hi := Jet.i_ok C x b
  have hu := h.pos_ok hx hp
  have hv := hi.mul (h.vel_ok hx hp) hx hp
  have ha := ((hu.add hv).add (hi.mul (Jet.left_ok C x b) hx hp)).cut
  have hd := ((hu.sub hv).sub (hi.mul (Jet.right_ok C x b) hx hp)).cut
  refine ⟨h.torque_ok hx hp,?_⟩
  rintro (_|_|_|_|_|_|_|_)
  · exact hi
  · exact h.work_ok hx hp
  · exact ha
  · exact hd
  · exact ha.bar
  · exact hd.bar
  · exact Exterior.range_ok hx hp
  · exact h.pace_ok hx hp

theorem build_ok (hx : Region x p b) (hp : C.speed.Allows p)
    (h : build C = some v) : v.Valid C x b := by
  obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp h
  exact init_ok (Exterior.construct_ok hx hp hg) hx hp

end Rates

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
