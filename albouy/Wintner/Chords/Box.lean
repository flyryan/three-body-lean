module

public import Chords.Miss

/-! Nothing off the diagonal can lie too near the exposed corner. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

namespace Wedge
variable (p : Wedge D q a b c x y) (S : SystemOn D q m)
include p S

theorem box (i) : i=b ∨ x i+y i=1 ∨ 1≤x i ∧ 1≤y i := by
  by_cases g : i=b
  · exact .inl g
  refine .inr (or_iff_not_imp_right.mpr fun h => ?_)
  by_cases e : y i=0
  · have k := (p.px i).lt_of_ne (by
      intro z;apply g;exact p.ii S.run.apart (z.symm.trans p.bx.symm) (e.trans p.by0.symm))
    rw [←p.sum_eq S (i:=c) (by rw [p.cx];exact k) (by rw [e,p.cy]; exact zero_lt_one),
      p.cx,p.cy,zero_add]
  by_cases f : x i<1
  · rw [p.sum_eq S (j:=a) (by rw [p.ax];exact f)
      (by rw [p.ay];exact (p.py i).lt_of_ne (Ne.symm e)),p.ax,p.ay,add_zero]
  have t := le_of_not_gt f
  have k : y i < 1 := lt_of_not_ge (fun v => h ⟨t,v⟩)
  rw [←p.sum_eq S (i:=c) (by rw [p.cx];exact lt_of_lt_of_le zero_lt_one t)
    (by rw [p.cy];exact k),p.cx,p.cy,zero_add]

theorem floor (h : y i=0) : i=a ∨ i=b := by
  rcases p.box S i with g|g|g
  · exact .inr g
  · left;apply p.ii S.run.apart
    · rw [p.ax];simpa only [h,add_zero] using g
    exact h.trans p.ay.symm
  exact False.elim (by linarith [g.2])

theorem wall (h : x i=0) : i=c ∨ i=b := p.flip.floor S h

theorem right (h : i≠c) (g : i≠b) : 0<x i :=
  (p.px i).lt_of_ne fun z => ((p.wall S z.symm).elim h g)

theorem up (h : i≠a) (g : i≠b) : 0<y i := p.flip.right S h g

end Wedge
end Chords
