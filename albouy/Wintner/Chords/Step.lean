module

public import Chords.Support

/-! Opposite external triangles have equal chord multipliers. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

def offset (x y : ι→F) (t : F) (i) := 1-x i+(t-1)*y i

structure Step (D : Derivation ℤ F F) (q : Row ι F) (a b c d : ι)
    (x y : ι→F) (t : F) : Prop where
  corner : Wedge D q a b c x y
  lower : 1≤t
  dx : x d=t
  dy : y d=1
  other : Wedge D q b a d (offset x y t) y

theorem Wedge.step (p : Wedge D q a b c x y) (S : SystemOn D q m) :
    ∃ d t, Step D q a b c d x y t := by
  obtain ⟨d,h,w⟩ := p.far S
  obtain ⟨low,g⟩ := p.outward S h w
  refine ⟨d,x d,p,low,rfl,g,?_⟩
  unfold offset
  simpa only [g,div_one] using p.next h w

namespace Step
variable (u : Step D q a b c d x y t) (v : Step D q c b a e y x r) (S : SystemOn D q m)
include u S

theorem first (k : t=1) (ie : x i=1) (g : y i≠0) : i=d := by
  have w := u.other.wall S (i:=i) (by simp [offset,k,ie])
  exact w.resolve_right (fun h => g (by rw [h,u.corner.ay]))

include v
theorem agree : t=r := by
  rcases u.lower.eq_or_lt with w|w
  · have h := u.first S w.symm v.dy (by rw [v.dx];exact (zero_lt_one.trans_le v.lower).ne')
    rw [w.symm,←v.dx,h,u.dy]
  rcases v.lower.eq_or_lt with g|g
  · have h := v.first S g.symm u.dy (by rw [u.dx];exact (zero_lt_one.trans w).ne')
    rw [g.symm,←u.dx,h,v.dy]
  have h := u.corner.sum_eq S (i:=e) (j:=d) (by rw [v.dy,u.dx];exact w)
    (by rw [u.dy,v.dx];exact g)
  rw [v.dy,u.dx,v.dx,u.dy] at h
  linarith
end Step
end Chords
