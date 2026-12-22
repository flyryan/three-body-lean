import IsoFlexFrame

/-! Translate variation of the ratio to variation of the physical velocities. -/
namespace Three.IsoFlex
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ} {F W : E → E}
  {x y u v R α γ I k j : E}


theorem positions (l : Law W) (f : W I=0) (n : I≠0)
    (a : W (up I x y)=0) (b : W (down I x y)=0) :
    W x=0 ∧ W y=0 := by
  rw [up,l.add,prodD l,f,zero_mul,zero_add] at a
  rw [down,l.sub,prodD l,f,zero_mul,zero_add] at b
  constructor
  · linear_combination (a+b)/2
  apply mul_left_cancel₀ n
  linear_combination (a-b)/2

theorem velocities (l : Law W) (f : W I=0) (r : bar I u v≠0)
    (d : W (vel I u v/bar I u v)=1) : W u≠0 ∨ W v≠0 := by
  by_contra! z
  have m : (2:E)≠0:=by norm_num
  have a : W (vel I u v)=0 := by
    rw [vel,quotient l m,up,l.add,prodD l,z.1,z.2,f,LineWall.digit l];ring
  have b : W (bar I u v)=0 := by
    rw [bar,quotient l m,down,l.sub,prodD l,z.1,z.2,f,LineWall.digit l];ring
  rw [quotient l r,a,b,zero_div,mul_zero,zero_div,sub_zero] at d
  exact zero_ne_one d

end
end Three.IsoFlex
