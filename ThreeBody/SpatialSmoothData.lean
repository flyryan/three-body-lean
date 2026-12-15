module

public import ThreeBody.SpatialSmoothTerminal

/-! # A smooth state on the regular clock, including at binary contact -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

/-- Radius and radial pairing are coordinates of their own. This keeps
the vector field smooth even when the pair separation vector vanishes. -/
abbrev Data := ((ℝ × ℝ) × (E × E)) × ((ℝ × E) × (E × E)) × ℝ

def pack (r a : ℝ) (x w : E) (h : ℝ) (b y v : E) (j : ℝ) : Data :=
  (((r,a),(x,w)),((h,b),(y,v)),j)

def data (g : Sweep p k) (t : ℝ) : Data :=
  let z := g.point t
  pack (g.radius t) (g.radial t) z.x z.w z.h z.a z.y z.v (z.j 2)

def fieldWith (f g : Data → E) (z : Data) : Data :=
  let r := z.1.1.1
  let a := z.1.1.2
  let x := z.1.2.1
  let w := z.1.2.2
  let h := z.2.1.1.1
  let b := z.2.1.1.2
  let v := z.2.1.2.2
  pack a (2+(2*h+⟪x,f z⟫)*r) w (((2*h) • x - (2:ℝ) • b) + r^2 • f z)
    ⟪w,f z⟫ (reaction 2 x w (f z)) (r • v) (r • g z)
    (r*(x 0*(f z) 1 - x 1*(f z) 0))

def field : Data → Data :=
  fieldWith (fun z => tide z.1.2.1 z.2.1.2.1) (fun z => farForce z.1.2.1 z.2.1.2.1)

def initialData (p k : ℝ) : Data :=
  pack 1 0 base (k • normal) (k^2/2-2) ((k^2/2-1) • base) ((500:ℝ) • axis) (p • axis) k

lemma starts (g : Sweep p k) : data g 0 = initialData p k := by
  have hg : g.point 0 = release p k := (g.trial.stream g.ray).start
  have hr : g.radius 0 = 1 := by rw [Sweep.radius,g.ray.start,g.release]
  have hj : (g.point 0).j 2 = k := g.initial
  simp only [data,hj]
  rw [hg,hr,g.start.2]
  rfl

lemma equation (g : Sweep p k) (hs : 0 ≤ s) :
    HasDerivAt (data g) (field (data g s)) s := by
  have h : System g.point s := (g.trial.stream g.ray).motion _ hs
  have hd : HasDerivAt (fun t => (g.point t).x) (g.point s).w s := g.ray.inner_position hs
  have he := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).hasFDerivAt.comp_hasDerivAt s h.rotation
  have hr := g.radial_rate hs
  rw [Sweep.force,←g.point_tide] at hr
  exact ((g.radius_rate hs).prodMk hr |>.prodMk (hd.prodMk h.impulse)).prodMk
    (((h.energy.prodMk h.vector).prodMk (h.outside.prodMk h.velocity)).prodMk he)

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
