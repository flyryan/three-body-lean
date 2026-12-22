import IsoConicFrame

/-! Construct the covering coordinate from the two positions and the physical distance. -/
namespace Three.IsoConic
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {I k j x y u v R d T z α e : E}


structure Cover (I k j x y d T : E) : Prop extends Frame I k j where
  nx : x≠0
  nd : d≠0
  nz : down I x y≠0
  nt : T≠0
  upper : up I x y=down I x y*A k j T
  signed : k*down I x y*(T-T⁻¹)= -2*I*j*d

omit [CharZero E] in
lemma conic (g : Frame I k j) (b : d^2=x^2+k^2*y^2) :
    (k^2*I*y-x)^2-(I*j*d)^2=(k*down I x y)^2 := by
  rw [mul_pow,mul_pow,show j^2=k^2-1 from g.relation,b]
  unfold down
  linear_combination -(x^2+k^2*y^2)*(k^2-1)*g.sq +
    (k^4-k^2)*y^2*g.sq

omit [CharZero E] in
lemma scale_pair (g : Frame I k j) (n : down I x y≠0)
    (b : d^2=x^2+k^2*y^2) :
    ∃ T : E, T≠0 ∧ T+T⁻¹=2*(k^2*I*y-x)/(k*down I x y) ∧
      k*down I x y*(T-T⁻¹)= -2*I*j*d := by
  let z := k*down I x y
  let U := k^2*I*y-x
  let V := I*j*d
  have m : z≠0 := mul_ne_zero g.nk n
  have a : (U-V)*(U+V)=z^2 := by
    rw [mul_comm,←sq_sub_sq]
    exact conic g b
  have t : (U-V)/z*((U+V)/z)=1 := by
    rw [div_mul_div_comm,a,←sq,div_self (pow_ne_zero _ m)]
  refine ⟨(U-V)/z,left_ne_zero_of_mul (t.symm ▸ one_ne_zero),?_,?_⟩
  · rw [inv_eq_of_mul_eq_one_right t,←add_div]
    congr 1
    dsimp only [U]
    ring
  change z*((U-V)/z-((U-V)/z)⁻¹) = _
  rw [inv_eq_of_mul_eq_one_right t,←sub_div,mul_div_cancel₀ _ m]
  unfold V
  ring

end
end Three.IsoConic
