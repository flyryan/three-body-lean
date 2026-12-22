import LineCentralFinal

/-! Construct a nonreal quadratic invariant of a symmetric Euler direction. -/
namespace Three.LineComplex
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s : E} {i : K →+* E} {a b c : ℝ} {w : ℚ}
  {A B R t U V : K} {F X Y : Fin (n+1) → E} {k : ℝ →+* K}


theorem quadratic [IsAlgClosed K] {x y u : K} (h : x≠0) :
    ∃ r : K, x*r^2+y*r+u=0 := by
  obtain ⟨p,g⟩ := IsAlgClosed.exists_pow_nat_eq (y^2-4*x*u) zero_lt_two
  refine ⟨(p-y)/(2*x),?_⟩
  field_simp
  linear_combination g

theorem outside [IsAlgClosed K] (ha : 0<a) (hb : 0<b) (l : 2*b<a) (k : ℝ →+* K) :
    ∃ R : K, (k a+k b)*R^2-k b*R+k a=0 ∧ ∀ r : ℝ, R≠k r := by
  obtain ⟨R,h⟩ := quadratic (u:=k a) (y:=-k b) (x:=k a+k b)
    (by rw [←map_add,map_ne_zero_iff _ k.injective]; positivity)
  rw [neg_mul,←sub_eq_add_neg] at h
  refine ⟨R,h,fun r e => ?_⟩
  rw [e] at h
  have zero : (a+b)*r^2-b*r+a=0 := by
    apply k.injective
    simpa only [map_add,map_pow,map_mul,map_sub,map_zero] using h
  have d : 0 < 4*a*(a+b)-b^2 := by nlinarith
  have k' : (2*(a+b)*r-b)^2+(4*a*(a+b)-b^2)=0 := by
    linear_combination 4*(a+b)*zero
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) d).ne' k'

theorem lift [IsAlgClosed K] (R : K) (r : ∀ x : ℝ, R≠k x) :
    ∃ t : K, (1+t)^2=t*R ∧ t≠0 ∧ 1+t≠0 := by
  obtain ⟨t,h⟩ := quadratic (x:=(1:K)) (y:=2-R) (u:=1) one_ne_zero
  have e : (1+t)^2=t*R := by linear_combination h
  have n : t≠0 := by intro y; simp [y] at e
  refine ⟨t,e,n,?_⟩
  intro y
  rw [y,zero_pow (by decide)] at e
  exact r 0 (by rw [map_zero]; exact (mul_eq_zero.mp e.symm).resolve_left n)

end
end Three.LineComplex
