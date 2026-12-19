module

public import Axis.Mate

/-! Two adjacent cancelling edges force the two other masses to agree. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


theorem ratios {B J K x y r N : F} (n : N≠0)
    (h : B*x+J*y+K*r=0) (j : 2*(J*y)*(x-y)= -N) (k : 2*(K*r)*(x-r)= -N) :
    K*(B+J)*(x-r)^2=J*(B+K)*(x-y)^2 := by
  apply mul_left_cancel₀ n
  linear_combination
    -2*J*K*(x-y)*(x-r)*((x-r)-(x-y))*h+
    K*(J*((x-r)-(x-y))*(x-r)+B*(x-r)^2)*j+
    J*(K*((x-r)-(x-y))*(x-y)-B*(x-y)^2)*k

theorem equal_masses {B J K x y r : F} (b : 0<B) (s : 0<J) (t : 0<K)
    (p : x≠y) (q : x≠r)
    (e : K*(B+J)*(x-r)^2=J*(B+K)*(x-y)^2)
    (w : B*J/|x-y|=B*K/|x-r|) : J=K := by
  have l : J*|x-r|=K*|x-y| := by
    apply mul_left_cancel₀ b.ne'
    rw [←mul_assoc,←mul_assoc]
    exact (div_eq_div_iff (abs_ne_zero.mpr (sub_ne_zero.mpr p))
      (abs_ne_zero.mpr (sub_ne_zero.mpr q))).mp w
  have eq := congrArg (fun a => a^2) l
  simp only [mul_pow,sq_abs] at eq
  have d : 0<B*(J^2+J*K+K^2)+J*K*(J+K) := by positivity
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr p))
  apply mul_right_cancel₀ d.ne'
  linear_combination - J^2*e + K*(B+J)*eq

end Axis
