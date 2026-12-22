import IsoConicPoint

/-! Both energy denominators in a common rational variable. -/
namespace Three.IsoConic
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {I k j x y u v R d T z α e : E}


omit [CharZero E] in
theorem cover (g : Frame I k j) (n : x≠0) (m : x^2+y^2≠0)
    (a : d≠0) (b : d^2=x^2+k^2*y^2) :
    ∃ T, Cover I k j x y d T := by
  have z:=(nonzero g.sq m).2
  obtain ⟨T,t,p,q⟩ := scale_pair g z b
  refine ⟨T,g,n,a,z,t,?_,q⟩
  rw [A,IsoCover.read,p,IsoParameters.shift,IsoParameters.scale]
  field_simp [g.nk,g.nj]
  unfold up down
  linear_combination (x+I*y)*g.relation

variable (g : Cover I k j x y d T)
include g

omit [CharZero E] in
theorem Cover.sum : down I x y*(A k j T+1)=2*x := by
  rw [mul_add,←g.upper,up,down]
  ring

theorem Cover.first : A k j T+1 ≠0 :=
  right_ne_zero_of_mul (g.sum.symm ▸ mul_ne_zero (by norm_num : (2:E)≠0) g.nx)

theorem Cover.second : T-T⁻¹≠0 := by
  apply right_ne_zero_of_mul (a:=k*down I x y)
  rw [g.signed]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) g.ne) g.nj) g.nd

theorem Cover.energy (α e : E) :
    (α/down I x y)/(A k j T+1)+(eta I k j α e/down I x y)/(T-T⁻¹)
      = (α/x+α*e/d)/2 := by
  rw [div_div,div_div,g.sum,eta,div_div,←mul_assoc k,g.signed]
  field_simp [g.ne,g.nx,g.nj,g.nd]

end
end Three.IsoConic
