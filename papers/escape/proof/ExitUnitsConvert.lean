import ExitUnitsValue

/-! Rescaling the clock and the common product root. -/
namespace Three.ExitUnits
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitPolar ExitDrift
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}
  {T L H : K}


omit [CharZero K] [CharZero E] in
theorem convert (i : K →+* E) (s r : E) (a b h c q U V X Y W L : K)
    (t : T≠0) :
    term i s r (T*a) (T*b) (T*h) (L*c) (L*q) (T*U) (T*V) (T^2*X) (T^2*Y) (L*W)=
      i L * term i (s/i T) (r/i T^2) a b h c q U V X Y W := by
  have d:=(_root_.map_ne_zero i).mpr t
  simp only [term,map_mul,map_pow]
  have w := binary_scale (i T) (i L) (i a) (i b) (i h) (i c) (i q)
    (i U) (i V) (i X) (i Y) (i W) (s/i T)
  rw [mul_div_cancel₀ _ d] at w
  rw [w,div_pow,div_div_eq_mul_div]
  ring

omit [CharZero K] [CharZero E] in
lemma convert_size (i : K →+* E) (t : T≠0)
    (z : r^2=size (i T) (i (T*b)) (i (T*h)) s) :
    (r/i T^2)^2=size 1 (i b) (i h) (s/i T) := by
  have d := (_root_.map_ne_zero i).mpr t
  have w:=size_scale (i T) 1 (i b) (i h) (s/i T)
  rw [mul_one,mul_div_cancel₀ _ d] at w
  rw [div_pow,z,map_mul,map_mul,w,←pow_mul,show 2*2=4 by decide]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ d)

end
end Three.ExitUnits
