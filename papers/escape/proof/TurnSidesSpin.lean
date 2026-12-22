import TurnSidesRead

/-! The coefficient of the double angular pole when the altitude rotates. -/
namespace Three.TurnSides
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Here P D z R w b e γ T S h r)
include v


omit [CharZero E] in
theorem top_source (j : N r=0) (p : w∉P.S) (t : T=0) :
    Value P (logD D z b/z⁻¹) (2*r*(S/(2*r)^2)) := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have k:=((v.data.vanish.pow 2).mul ((gravity v).mul (inverse_at_pole p))).add
    ((P.const S).div ((gap_zero v j).pow 2) (pow_ne_zero _ (mul_ne_zero (by norm_num) v.nr)))
  rw [mul_zero,mul_zero,zero_add] at k
  have g : logD D z b/z⁻¹=
      2*R*(z^2*(pull R*w⁻¹)+P.i S/(N R/z)^2) := by
    rw [logD,v.state.speed,spin,t,map_zero,zero_sub,sub_neg_eq_add]
    field_simp [v.data.nz,v.state.nn,v.state.nw]
  rw [g]
  exact (two.mul (value v)).mul k

theorem height (j : N r=0) (p : w∉P.S) (t : T=0) (s : S≠0) : False := by
  obtain ⟨q,n,g⟩:=v.data.pole p
  obtain ⟨m,f⟩:=v.data.value v.state.nb
  have k:=top_source v j p t
  have x : Value P (ratio (logD D z) z⁻¹) (((-1):ℚ):K) := by
    rw [ratio_inv v.data.law v.data.nz]
    simpa using (uniform v.data).neg
  have nr:=mul_ne_zero (by norm_num : (2:K)≠0) v.nr
  obtain ⟨y,u,_⟩:=leading v.data (inv_ne_zero v.data.nz) v.state.nb x f k
    (mul_ne_zero nr (div_ne_zero s (pow_ne_zero _ nr)))
  have r₀ : m= -1:=u.resolve_right (by intro a;have h:=a.2;norm_num at h)
  have a:=((v.data.vanish.pow 2).mul y).mul (gravity_force v p)
  rw [zero_pow (by decide : 2≠0),zero_mul,zero_mul,
    show z^2*(z⁻¹/b)=z/b by field_simp [v.data.nz]] at a
  have h:=direction v j g f a
  have e : 2*(q^2-q+q*m/2)+q=0:=by
    apply Rat.cast_injective (α:=K)
    push_cast
    exact h
  rw [r₀] at e
  nlinarith

end
end Three.TurnSides
