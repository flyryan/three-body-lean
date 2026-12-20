import LineSpreadFinite

/-! Transformations of both moments for the three binary charts. -/
namespace Three.LineSpread
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


omit [CharZero K] [CharZero E] in
theorem back (o : s≠0) (v : spread F=i d+i e*s+i f*s^2) :
    spread (fun k => F k/s)=i f+i e*s⁻¹+i d*s⁻¹^2 := by
  rw [inverse,v]
  field_simp
  ring

omit [CharZero K] [CharZero E] in
theorem outer (v : spread F=i d+i e*s+i f*s^2) :
    spread F=i (d-e+f)+i (e-2*f)*(1+s)+i f*(1+s)^2 := by
  rw [v,map_add,map_sub,map_sub,map_mul,map_ofNat]
  ring

omit [CharZero K] in
theorem sums {mu : E} (u : z*avg F=mu) (v : spread F=i d+i e*z+i f*z^2) :
    ∑ k, (z*F k-mu)^2=((n:E)+1)*z^2*(i d+i e*z+i f*z^2) := by
  have g := scale z F
  rw [spread,avg_mul,u,v] at g
  rw [LineAverage.sum,g,mul_assoc]

omit [CharZero K] [CharZero E] in
theorem reverse_form (a b c : K) (o : s≠0) (p : 1+s≠0) (i : K →+* E) :
    form i s a b c 0 (4*(a+c)) (2*(a+c))/s =
      form i s⁻¹ c b a 0 (4*(c+a)) (2*(c+a)) := by
  unfold form LineWall.cap
  simp only [mul_zero,zero_div,sub_zero,map_mul,map_ofNat,map_add]
  rw [show 1+s⁻¹=(1+s)/s by field_simp; ring]
  field_simp
  ring

end
end Three.LineSpread
