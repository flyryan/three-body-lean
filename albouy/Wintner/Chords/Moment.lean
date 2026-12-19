module

public import Chords.Work

/-! Forces vanishing at the same exposed point have proportional first moments. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable [Fintype ι]

def weighted (m x : ι→F) := ∑ i, m i*x i

def polar (m x y : ι→F) (i : ι) :=
  weighted m x * y i - weighted m y * x i

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem polar_eq {h : ι→F} {u v : F} (g : ∀ i, h i=u*x i+v*y i)
    (e : work m (fun _ => 1) h=0) (i : ι) :
    weighted m x * h i = v * polar m x y i := by
  have k : u * weighted m x + v * weighted m y=0 := by
    rw [←e]
    simp only [work,g,weighted,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [g,polar]
  linear_combination x i * k

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem moment_eq {h z : ι→F} {u v : F} (g : ∀ i, h i=u*x i+v*y i)
    (e : work m (fun _ => 1) h=0) :
    weighted m x * work m z h = v * work m z (polar m x y) := by
  simp only [work,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,polar_eq g e i,mul_left_comm v]

theorem moment_axis (m x y : ι→F) (r : F) :
    work m y (load m x y r) + r * work m x (load m x y r) = 0 := by
  rw [←work_slope m x y r]
  simp only [work,slope,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem direction {u v : F} (g : ∀ i,load m x y r i=u*x i+v*y i)
    (h : 0 < weighted m x) (n : work m x (load m x y r)<0) :
    work m x (polar m x y) ≠ 0 ∧
      work m y (polar m x y) + r * work m x (polar m x y) = 0 := by
  have e := work_one m x y r
  have f := moment_eq (z:=x) g e
  have a := mul_ne_zero h.ne' n.ne
  rw [f] at a
  refine ⟨right_ne_zero_of_mul a,?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul a)
  rw [mul_zero,mul_add,mul_left_comm v r,←f,←moment_eq (z:=y) g e,
    mul_left_comm r,←mul_add,moment_axis,mul_zero]

end Chords
