module

public import Chords.Hex
public import Chords.Unit

/-! Force comparison on a side and its parallel three-point diameter. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable {o : ι}

namespace Hex
variable (p : Hex D q x y a b c d e f o)
include p

omit [Roots F] in
theorem loads (m : ι→F) (i : ι) (h : y i=1) :
    load m x y 0 i=m c*kick (0-x i) + (m d*kick (2-x i) + m o*kick (1-x i)) := by
  classical
  have cx := p.fan.west.corner.cx
  have dx := p.fan.west.dx
  have cd : c≠d := fun t => by have := congrArg x t;linarith
  have co : c≠o := fun t => by have := congrArg x t;linarith [p.ox]
  have od : o≠d := fun t => by have := congrArg x t;linarith [p.ox]
  have g : ∑ j∈({c,d,o}:Finset ι),m j*part x y 0 i j = load m x y 0 i := by
    apply sum_subset (subset_univ _)
    intro j _ n
    have k : y j ≠ 1 := by
      intro z;apply n;simpa only [mem_insert,mem_singleton] using p.row j z
    simp [part,slope,h,k]
  rw [←g,sum_insert (by simp [cd,co]),sum_pair od.symm]
  simp only [part,slope,h,p.fan.west.dy,p.fan.west.corner.cy,p.oy,zero_mul,
    add_zero,ite_true,cx,dx,p.ox]

theorem endpoints (S : SystemOn D q m) :
    m c=m d ∧ m a+m b=m o+m c/4 := by
  have k := p.fan.west.corner
  have l := k.horizontal S c o (by simp [slope,k.cy,p.oy])
  have r := k.horizontal S o d (by simp [slope,p.oy,p.fan.west.dy])
  rw [p.loads m o p.oy,p.loads m c k.cy,k.cx,p.ox] at l
  rw [p.loads m d p.fan.west.dy,p.loads m o p.oy,p.ox,p.fan.west.dx] at r
  norm_num [kick] at l r
  constructor <;> linarith

theorem mass (S : SystemOn D q m) :
    m b=m a ∧ m c=m a ∧ m d=m a ∧ m e=m a ∧ m f=m a ∧ m o=7*m a/4 := by
  have h := p.endpoints S
  have k := (p.turn S).endpoints S
  have t := ((p.turn S).turn S).endpoints S
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Hex
end Chords
