module

public import Chords.Fan

/-! Any third point on CD is its midpoint and forces multiplier two. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

namespace Fan
variable (p : Fan D q a b c d e x y t) (S : SystemOn D q m)
include p S

theorem middle (h : y i=1) (c' : i≠c) (d' : i≠d) : x i=1 := by
  have a' : i≠a := fun w => zero_ne_one (p.west.corner.ay.symm.trans (w ▸ h))
  have b' : i≠b := fun w => zero_ne_one (p.west.corner.by0.symm.trans (w ▸ h))
  have g : 1 ≤ x i := by
    rcases p.range S a' b' c' with s|⟨_,_,s⟩
    · exact s.1
    linarith
  have aux : offset x y t i ≠ 0 :=
    fun z => (p.west.other.wall S z).elim d' a'
  have v := (p.west.other.px i).lt_of_ne (Ne.symm aux)
  rw [offset,h] at v
  rcases g.eq_or_lt with h|h'
  · exact h.symm
  have k := p.west.corner.sum_eq S (i:=e) (j:=i)
    (by rw [p.east.dy];exact h') (by rw [p.east.dx,h];linarith)
  rw [p.east.dx,p.east.dy,h] at k
  linarith

theorem two (h : y i=1) (c' : i≠c) (d' : i≠d) :
    x i=1 ∧ t=2 := by
  obtain ⟨_,z⟩ := p.advance S
  have g := p.middle S h c' d'
  have k := z.middle S h d' c'
  rw [offset,h,g] at k
  exact ⟨g,by linarith⟩

theorem extend :
    ∃ f, y f=t ∧ x f=t*(t-1) ∧ Fan D q b a d c f (offset x y t) y t := by
  obtain ⟨f,z⟩ := p.advance S
  have g := z.east.dy
  rw [offset,z.east.dx] at g
  exact ⟨f,z.east.dx,by linear_combination -g,z⟩

end Fan
end Chords
