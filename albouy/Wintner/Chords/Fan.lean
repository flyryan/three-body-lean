module

public import Chords.Step

/-! The same multiplier persists on crossing to the next corner. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

structure Fan (D : Derivation ℤ F F) (q : Row ι F) (a b c d e : ι)
    (x y : ι→F) (t : F) : Prop where
  west : Step D q a b c d x y t
  east : Step D q c b a e y x t

theorem Wedge.fan (p : Wedge D q a b c x y) (S : SystemOn D q m) :
    ∃ d e t, Fan D q a b c d e x y t := by
  obtain ⟨d,t,u⟩ := p.step S
  obtain ⟨e,r,v⟩ := p.flip.step S
  rw [← u.agree v S] at v
  exact ⟨d,e,t,u,v⟩

namespace Fan
variable (p : Fan D q a b c d e x y t)
include p

omit [IsStrictOrderedRing F] [Fintype ι] [Roots F] in
theorem flip : Fan D q c b a e d y x t := ⟨p.east,p.west⟩

omit [IsStrictOrderedRing F] [Fintype ι] [Roots F] in
theorem back : Step D q b a d c (offset x y t) y t := by
  have e : offset (offset x y t) y t=x := by
    funext j;unfold offset;ring
  have z := p.west.corner
  refine ⟨p.west.other,p.west.lower,?_,z.cy,?_⟩
  · rw [offset,z.cx,z.cy];ring
  rw [e];exact z

theorem advance (S : SystemOn D q m) :
    ∃ f,Fan D q b a d c f (offset x y t) y t := by
  obtain ⟨f,r,v⟩ := p.west.other.flip.step S
  rw [←p.back.agree v S] at v
  exact ⟨f,p.back,v⟩

theorem below (S : SystemOn D q m) (ha : i≠a) (hb : i≠b) (h : y i<1) :
    (1+t)*y i=1 := by
  have k := p.west.corner.up S ha hb
  have e : x i+y i=1 := by
    rcases p.west.corner.box S i with f|f|f
    · contradiction
    · exact f
    linarith
  rcases p.west.other.box S i with g|g|g
  · contradiction
  · rw [offset] at g;linear_combination g+e
  linarith

theorem range (S : SystemOn D q m) (ha : i≠a) (hb : i≠b) (hc : i≠c) :
    1≤x i ∧ 1≤y i ∨ (t=1 ∧ x i=1/2 ∧ y i=1/2) := by
  rcases p.west.corner.box S i with f|f|f
  · contradiction
  · have zx := p.west.corner.right S hc hb
    have zy := p.west.corner.up S ha hb
    have xh := p.flip.below S hc hb (show x i<1 by linarith)
    have yh := p.below S ha hb (show y i<1 by linarith)
    have ht : t=1 := by linear_combination xh+yh-(1+t)*f
    rw [ht] at xh yh
    exact .inr ⟨ht,by linarith,by linarith⟩
  exact .inl f

end Fan
end Chords
