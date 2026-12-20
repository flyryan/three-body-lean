import LineBinaryBound

/-! The leading pole and the regular branch have different resonance indices. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}
  {T W R : E} {l v : K} {m : ℕ} {ρ : ℚ}


omit [CharZero E] in
theorem low (n : d≠0) (ρ : ℚ) (h : 0<ρ) (b : chi d (d/2) (ρ:K)=0) : ((3:ℕ):ℚ) ≤ ρ := by
  have f : ((ρ:K)-3)*((ρ:K)+2)=0 := by
    apply mul_left_cancel₀ n
    unfold chi at b
    linear_combination 2*b
  have p : (ρ-3)*(ρ+2)=0 := by exact_mod_cast f
  rw [mul_eq_zero] at p
  push_cast
  rcases p with e|e <;> linarith

omit [CharZero E] in
theorem high (n : d≠0) (ρ : ℚ) (_h : 0<ρ) (b : chi d (2*d) (ρ:K)=0) : ((1:ℕ):ℚ) ≤ ρ := by
  have f : ((ρ:K)-1)*(2*(ρ:K)-3)=0 := by
    apply mul_left_cancel₀ n
    unfold chi at b
    linear_combination b
  have p : (ρ-1)*(2*ρ-3)=0 := by exact_mod_cast f
  rw [mul_eq_zero] at p
  push_cast
  rcases p with e|e <;> linarith

theorem resonance (u : Data P H z) (c : Value P C (-d)) (g : Value P Q (4*d))
    (b : Value P L (d/2)) (f : Value P T (d/2)) (e : op H C Q L=0)
    (a : Value P (op H C Q T/z^3) v) (n : d≠0) :
    (L-T)/z^3∈P.S ∧ v=0 := by
  have p := bound u c g b f e a.reg (low n)
  refine ⟨p,?_⟩
  by_cases m : L-T=0
  · rw [←sub_eq_zero.mp m,e,zero_div] at a
    exact a.unique P.zero
  obtain ⟨ρ,_,h,I,i,r⟩ := multiplier u c g b f e 3 m
  obtain ⟨t,k⟩ := u.full _ p
  have s := k.mul i
  rw [r] at s
  have eq := s.unique a.neg
  by_cases o : t=0
  · rw [o,zero_mul] at eq
    exact (neg_eq_zero.mp eq.symm)
  have y := h.unique (unit_value u.quiet p (k.unit o))
  have t' : (ρ:K)=3 := by simpa using sub_eq_zero.mp y
  rw [t',chi] at eq
  linear_combination eq

end
end Three.LineBinary
