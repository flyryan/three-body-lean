module

public import Chords.Diameter

/-! In the unit case the only possible extra point is the center. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

structure Square (m x y : ι→F) (a b c d : ι) : Prop where
  ax : x a=1
  ay : y a=0
  bx : x b=0
  by0 : y b=0
  cx : x c=0
  cy : y c=1
  dx : x d=1
  dy : y d=1
  massAC : m a=m c
  massBD : m b=m d
  labels : ∀ i,i=a ∨ i=b ∨ i=c ∨ i=d ∨ x i=1/2 ∧ y i=1/2

namespace Fan
variable (p : Fan D q a b c d e x y t) (S : SystemOn D q m)
include p S

theorem top_mass (h : t=1) :
    m c+m d=m a+m b := by
  have g := p.west.corner
  have k : Double x y 0 c d := by
    refine horizontal_iff.mpr ⟨g.cy.trans p.west.dy.symm,fun i w => ?_⟩
    by_contra! n
    have v := (p.two S (w.trans g.cy) n.1 n.2).2
    linarith
  exact parallel_unit (g.horizontal S) k (by rw [p.west.dx,h,g.cx,sub_zero])

theorem square (h : t=1) : Square m x y a b c d := by
  have p0 := p.west.corner
  have l := p.top_mass S h
  have r := p.flip.top_mass S h
  have g : e=d := p.west.first S h p.east.dy (by rw [p.east.dx,h];exact one_ne_zero)
  rw [g] at r
  refine ⟨p0.ax,p0.ay,p0.bx,p0.by0,p0.cx,p0.cy,p.west.dx.trans h,p.west.dy,
    by linarith,by linarith,fun i => ?_⟩
  by_cases ha : i=a
  · exact .inl ha
  by_cases hb : i=b
  · exact .inr (.inl hb)
  by_cases hc : i=c
  · exact .inr (.inr (.inl hc))
  refine .inr (.inr (.inr ?_))
  rcases p.range S ha hb hc with ⟨u,v⟩|⟨_,w⟩
  · have f := p.west.other.px i
    rw [offset,h] at f
    exact .inl (p.west.first S h (by linarith) (by linarith))
  exact .inr w
end Fan
end Chords
