module

public import ThreeBody.SpatialWeighLaunch

/-! # Reading the three accelerations of actual distances at release -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


def Acceleration (f : ℝ → Triple3) :=
  (deriv (deriv (fun t => ‖a (f t)‖)) 0,
    deriv (deriv (fun t => ‖b (f t)‖)) 0,
    deriv (deriv (fun t => ‖c (f t)‖)) 0)

lemma length_formula {x : Edge} {y z : Row} {d : Trace} {T i : ℝ}
    (h : Sides.Law T i d x.row y z) (hh : Same 2 x.row.s x.row.s)
    (hz : x.row.h 0 = 0) :
    curvature x.row.s = ‖x.q 0‖ * deriv (deriv (fun t => ‖x.q t‖)) 0 := by
  let l := fun t => ‖x.q t‖
  have hs : Same 2 l l := sqrt_row h.pos hh
  have hd := hs.left.diff
  have hf := hs.left.shift.diff
  have hv : deriv x.row.s =ᶠ[𝓝 (0:ℝ)] fun t => deriv l t*l t + l t*deriv l t := by
    filter_upwards [hd] with t ht
    change deriv (fun s => l s ^ 2) t = _
    simp only [pow_two]
    exact (ht.hasDerivAt.mul ht.hasDerivAt).deriv
  have hp : 0 < l 0 := by
    have hu := h.pos
    change 0 < l 0 ^ 2 at hu
    exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [←he] at hu; norm_num at hu)
  have h₀ : deriv l 0 = 0 := by
    have hi := hv.self_of_nhds.symm.trans h.size.eq.self_of_nhds
    change deriv l 0*l 0+l 0*deriv l 0 = 2*x.row.h 0 at hi
    rw [hz] at hi
    exact (mul_eq_zero.mp (show deriv l 0 * l 0 = 0 by linarith)).resolve_right hp.ne'
  have hm := hd.self_of_nhds.hasDerivAt
  have hk := hf.self_of_nhds.hasDerivAt
  change curvature x.row.s = l 0 * deriv (deriv l) 0
  rw [curvature,hv.deriv_eq]
  change deriv (deriv l * l + l * deriv l) 0 / 2 = _
  rw [((hk.mul hm).add (hm.mul hk)).deriv,h₀]
  ring

theorem at_rest (H : MaximalFlight M P 0 D f) (ho : Sundman.ordinary P) :
    Bends f = ((distances P).1*(Acceleration f).1,
      (distances P).2.1*(Acceleration f).2.1,(distances P).2.2*(Acceleration f).2.2) := by
  have hi := Sides.dynamics H ho
  have hh := (hi.regular 2).1.sizes
  have h₁ := length_formula (x := edge a f) hi.first hh.a
    (by simp [Edge.row,edge,H.velocity.deriv,a])
  have h₂ := length_formula (x := edge b f) hi.second hh.b
    (by simp [Edge.row,edge,H.velocity.deriv,b])
  have h₃ := length_formula (x := edge c f) hi.third hh.c
    (by simp [Edge.row,edge,H.velocity.deriv,c])
  rw [←H.position]
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- From a release at rest it is enough to take the three actual lengths
and the three second derivatives of those lengths in ordinary time. -/
theorem six (H : MaximalFlight M P 0 D f) (K : MaximalFlight N Q 0 F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hr : distances P = distances Q)
    (ha : Acceleration f = Acceleration g) (hc : M.G=N.G) : M=N := by
  apply rest H K hs hn hr _ hc
  rw [at_rest H hs.ordinary,at_rest K (hs.transfer hr).ordinary,hr,ha]

end ThreeBody.Space.Weighing
