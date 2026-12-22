import PhaseSpinFinal

/-! The complex phase represents a unit direction and admits an exact infinitesimal rotation. -/
namespace Three.PhasePair
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z ω a b : E}


theorem fixed (l : Law F) (i : I^2= -1) : F I=0 := by
  have t:=congrArg F i
  rw [powerD l,l.neg,l.one,neg_zero] at t
  have n : I≠0:=fun z=>by simp [z] at i
  simpa [n] using t

omit [CharZero E] in
theorem ne (i : I^2= -1) (s : a^2+b^2=1) : up I a b≠0 :=
  (IsoConic.nonzero i (by rw [s];exact one_ne_zero)).1

theorem rate (l : Law F) (i : I^2= -1)
    (r : F a= -ω*b) (t : F b=ω*a) : F (up I a b)=I*ω*up I a b := by
  rw [up,l.add,prodD l,fixed l i,r,t]
  linear_combination -ω*b*i

theorem normalize (l : Law W) (i : I^2= -1) (s : a^2+b^2=1)
    (h : W (up I a b)=1) :
    (I*a-b)*W a= -b ∧ (I*a-b)*W b=a := by
  have g:=congrArg W s
  rw [l.add,powerD l,powerD l,l.one] at g
  norm_num at g
  rw [up,l.add,prodD l,fixed l i] at h
  constructor
  · linear_combination I/2*g-b*h
  linear_combination a*h-g/2

end
end Three.PhasePair
