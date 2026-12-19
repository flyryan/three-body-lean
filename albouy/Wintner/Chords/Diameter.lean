module

public import Chords.Long
public import Chords.Extremes
public import Chords.Unit

/-! A heaviest supporting edge forces a third body on the long parallel chord. -/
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

theorem branch (maxi : MaximalEdge D q m a b) :
    t=1 ∨ t=2 ∧ ∃ o,x o=1 ∧ y o=1 := by
  rcases p.west.lower.eq_or_lt with h|h
  · exact .inl h.symm
  have g := p.west.corner
  by_cases k : ∃ i, y i=1 ∧ i≠c ∧ i≠d
  · obtain ⟨o,xo,co,d'⟩ := k
    obtain ⟨f,w⟩ := p.two S xo co d'
    exact .inr ⟨w,o,f,xo⟩
  have r : Double x y 0 c d := by
    refine horizontal_iff.mpr ⟨g.cy.trans p.west.dy.symm,fun i z => ?_⟩
    by_contra! v
    exact k ⟨i,z.trans g.cy,v⟩
  have s := (g.horizontal S).row r (by rw [p.west.dx,g.cx];linarith)
  rw [p.west.dx,g.cx,sub_zero] at s
  have u := maxi _ _ _ _ _ g.flip
  have v := maxi _ _ _ _ _ p.west.other.flip
  have z : 1 < t^3 := one_lt_pow₀ h (by decide)
  have w := lt_mul_of_one_lt_right (add_pos (S.run.pos a) (S.run.pos b)) z
  exfalso;linarith

end Fan
end Chords
