module

public import Chords.Rotate

/-! The two opposite corners leave just six vertices and the common center. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable {o : ι}

structure Hex (D : Derivation ℤ F F) (q : Row ι F) (x y : ι→F) (a b c d e f o : ι) :
    Prop where
  fan : Fan D q a b c d e x y 2
  fx : x f=2
  fy : y f=2
  ox : x o=1
  oy : y o=1
  cover : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e ∨ i=f ∨ i=o

theorem Fan.hex (p : Fan D q a b c d e x y 2) (S : SystemOn D q m)
    (xo : x o=1) (yo : y o=1) : ∃ f, Hex D q x y a b c d e f o := by
  obtain ⟨f,r,s,g⟩ := p.half S
  refine ⟨f,p,r,s,xo,yo,fun i => ?_⟩
  by_contra! k
  rcases p.cut S i with h|h|h|h
  · exact k.1 h
  · exact k.2.1 h
  · exact k.2.2.1 h
  rcases g.cut S i with l|l|l|l
  · exact k.2.2.2.2.1 l
  · exact k.2.2.2.2.2.1 l
  · exact k.2.2.2.1 l
  apply k.2.2.2.2.2.2
  unfold rev at l
  exact p.west.corner.ii S.run.apart (by linarith) (by linarith)

namespace Hex
variable (p : Hex D q x y a b c d e f o)
include p

theorem turn (S : SystemOn D q m) :
    Hex D q y (offset x y 2) d a b f c e o := by
  obtain ⟨i,r,s,g⟩ := p.fan.spin S
  have h := p.fan.west.corner.ii S.run.apart (r.trans p.fx.symm) (s.trans p.fy.symm)
  subst i
  refine ⟨g,p.fan.east.dx,?_,p.oy,?_,fun i => ?_⟩
  · rw [offset,p.fan.east.dx,p.fan.east.dy];ring
  · rw [offset,p.ox,p.oy];ring
  have l := p.cover i
  tauto

omit [Fintype ι] [Roots F] [IsStrictOrderedRing F] in
theorem row (i : ι) (h : y i=1) : i=c ∨ i=d ∨ i=o := by
  have g := p.fan.west.corner
  rcases p.cover i with e|e|e|e|e|e|e <;> subst i
  · exact (zero_ne_one (g.ay.symm.trans h)).elim
  · exact (zero_ne_one (g.by0.symm.trans h)).elim
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · have k := p.fan.east.dx.symm.trans h
    exact ((one_ne_zero : (1:F) ≠ 0) (by linear_combination k)).elim
  · have k := p.fy.symm.trans h
    exact ((one_ne_zero : (1:F) ≠ 0) (by linear_combination k)).elim
  exact .inr (.inr rfl)

end Hex
end Chords
