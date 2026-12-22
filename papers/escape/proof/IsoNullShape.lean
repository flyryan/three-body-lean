import IsoPositionsFinal

/-! No identically null position in the presence of changing shape. -/
namespace Three.IsoNull
noncomputable section
open ZPlane LogPole LinePole IsoRatio Polynomial
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} [CharZero E]


variable (m : Motion c e F x y u v R α γ) (j : area x y u v≠0)
include m j

theorem radius : F R≠0 := by
  intro h
  have a:=clock_step m j
  rw [clock,h,mul_zero] at a
  exact zero_ne_one a

theorem position : x^2+y^2≠0 := by
  intro h
  have w : (y/x)^2= -1 := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 m.nx)).mpr
    linear_combination h
  have s:=congrArg F w
  rw [powerD m.law,m.law.neg,m.law.one,ratio_time m] at s
  apply mul_ne_zero (mul_ne_zero (show (2:E)≠0 by norm_num) (IsoRatio.nonzero m j))
    (div_ne_zero j (pow_ne_zero 2 m.nx))
  norm_num only [Nat.cast_ofNat,pow_one,neg_zero] at s
  linear_combination s

theorem force_polynomial :
    (R^3+c e)^2+(c e)^2*γ*(R^2-1)≠0 := by
  intro z
  let K:=LineFlex.constants m.law
  let p : K := ⟨c e,m.fixed e⟩
  let q : K := ⟨γ,m.gm⟩
  let f : K[X] := (X^3+C p)^2+(C p)^2*C q*(X^2-1)
  have w : f ≠ 0 := by
    intro b
    have h := congrArg (fun t : K[X] => eval₂ K.subtype 0 t) b
    simp only [f,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,eval₂_one,eval₂_zero] at h
    change ((0:E)^3+c e)^2+(c e)^2*γ*((0:E)^2-1)=0 at h
    apply mul_ne_zero (by norm_num : (8:E)≠0) ((map_ne_zero c).mpr m.pos.ne')
    linear_combination -h-c e*m.units
  have h : AlgebraicOver K.subtype R := by
    refine ⟨f,w,?_⟩
    simp only [f,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,eval₂_one]
    exact z
  exact radius m j (h.fixed m.law (fun t => t.property))

end
end Three.IsoNull
