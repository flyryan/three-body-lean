module

public import Chords.Moment
public import Chords.Profile

/-! At a corner there is exactly one direction not seen from the vertex. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

namespace Wedge
variable (p : Wedge D q a b c x y)
include p

omit [Roots F] in
theorem no_load (m : ι→F) (h : 0<r) : load m x y r b=0 := by
  unfold load
  refine sum_eq_zero fun i _ => ?_
  rw [part]
  split
  · next e =>
      rw [slope,slope,p.bx,p.by0,mul_zero,add_zero] at e
      have f : x i=0 := by
        apply le_antisymm _ (p.px i)
        nlinarith [p.py i]
      rw [f,p.bx,sub_self,kick_zero,mul_zero]
  rw [mul_zero]

variable (S : SystemOn D q m)
include S

theorem positive : 0<weighted m x := by
  refine sum_pos' (fun i _ => mul_nonneg (S.run.pos i).le (p.px i)) ⟨a,mem_univ a,?_⟩
  rw [p.ax,mul_one]
  exact S.run.pos a

theorem polar_law (h : 0<r) (s : r∈still D)
    (a : slope x y r i=slope x y r j) (b' : x i≠x j) :
    work m x (polar m x y) ≠ 0 ∧
      work m y (polar m x y) + r * work m x (polar m x y)=0 := by
  obtain ⟨u,v,g⟩ := p.profile S s
  simp only [p.no_load m h,zero_add] at g
  exact direction g (p.positive S) (work_negative S.run.pos a b')

theorem sum_eq (h : x i < x j) (s : y j < y i) : x i+y i = x j+y j := by
  let r := (y i-y j)/(x j-x i)
  have rpos : 0<r := div_pos (sub_pos.mpr s) (sub_pos.mpr h)
  have rc : r∈still D := (still D).div_mem
    ((still D).sub_mem (p.chart.db _) (p.chart.db _))
    ((still D).sub_mem (p.chart.da _) (p.chart.da _))
  have e : slope x y r i=slope x y r j := by
    have t : r*(x j-x i) = y i-y j := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    rw [slope,slope];linear_combination -t
  have eq : slope x y 1 a=slope x y 1 c := by
    simp only [slope,p.ax,p.ay,p.cx,p.cy];ring
  have k := (p.polar_law S one_pos (one_mem _) eq (by rw [p.ax,p.cx]; exact one_ne_zero)).2
  obtain ⟨n,v⟩ := p.polar_law S rpos rc e h.ne
  have f : r=1 := mul_right_cancel₀ n (by linear_combination v-k)
  rw [f,slope,slope] at e
  linear_combination e

end Wedge
end Chords
