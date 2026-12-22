import IsoPairRates

/-! A square root of the squared altitude evolves with its measured rate. -/
namespace Three.IsoPair
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {G m M : ℝ}
  {F W : E → E} {x d a b y : E}


variable (s : Model c G m M F x d a b)
include s

omit [CharZero E] in
theorem altitude_ne (p : c (shape m M)*y^2=width x d) : y≠0 := by
  intro h
  exact s.nw (p.symm.trans (by rw [h];ring))

theorem altitude (p : c (shape m M)*y^2=width x d) : F y=b*y := by
  have z:=congrArg F p
  rw [prodD s.law,s.fixed,powerD s.law,s.height,←p] at z
  norm_num at z
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:E)≠0)
    (shape_ne s)) (altitude_ne s p))
  linear_combination z

omit [CharZero E] in
theorem form (p : c (shape m M)*y^2=width x d) :
    (2*d/x)^2-1=c (shape m M)*(y/x)^2 := by
  rw [div_pow,div_pow,←mul_div_assoc,p,width]
  field_simp [s.nx]
  ring

omit [CharZero E] in
theorem change (p : c (shape m M)*y^2=width x d) (n : a≠b) :
    area x y (a*x) (b*y)≠0 := by
  have l:=mul_ne_zero (mul_ne_zero s.nx (altitude_ne s p)) (sub_ne_zero.mpr n.symm)
  rw [area]
  convert l using 1
  ring

end
end Three.IsoPair
