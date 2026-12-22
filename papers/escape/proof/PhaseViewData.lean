import PhaseAxisFinal

/-! Normalize any nonzero component of a rotating vector to a unit phase. -/
namespace Three.PhaseView
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {C ω : E}


structure View (F : E → E) (X : V E) (x : E) (i : Fin 3) (z C b : E) : Prop where
  nz : z≠0
  nc : C≠0
  nb : b≠0
  fz : F z=0
  fc : F C=0
  unit : ((X i/x)/C)^2+b^2=1
  first : F (X i/x/C)= -(z/x^2)*b
  second : F b=z/x^2*(X i/x/C)

theorem square (l : Law F) (n : z≠0) (h : F (z^2)=0) : F z=0 := by
  rw [powerD l] at h
  simpa [n] using h

omit [CharZero E] in
theorem constant (l : Law F) (f : F a= -ω*b) (g : F b=ω*a) :
    F (a^2+b^2)=0 := by
  rw [l.add,powerD l,powerD l,f,g]
  norm_num
  ring

theorem normalize (l : Law F) (f : F a= -ω*b) (g : F b=ω*a)
    (h : a^2+b^2=C^2) (n : C≠0) :
    F C=0 ∧ (a/C)^2+(b/C)^2=1 ∧ F (a/C)= -ω*(b/C) ∧ F (b/C)=ω*(a/C) := by
  have c : F C=0:=square l n (by rw [←h,constant l f g])
  refine ⟨c,?_,?_,?_⟩
  · rw [div_pow,div_pow,←add_div,h,div_self (pow_ne_zero _ n)]
  · rw [quotient l n,f,c]
    ring
  rw [quotient l n,g,c]
  ring

end
end Three.PhaseView
