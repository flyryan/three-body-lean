import PhaseCirclePair

/-! The velocity parameter is free over the position field. -/
namespace Three.PhaseCircle
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic LineChart PhaseField
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z p q r : E}


variable (m : Orbit F x y u v d α β γ P Q)
include m

theorem size_mem : size u v∈base F x y := by
  exact (base F x y).div_mem (sum_mem m) (by norm_num)

theorem flux_mem (k : F I=0) : F (vel I u v)∈base F x y := by
  rw [flux m.law k,vel,up]
  let A:=base F x y
  exact A.div_mem (A.add_mem (first_mem m) (A.mul_mem (constant x y k) (second_mem m)))
    (by norm_num)

theorem free (i : I^2= -1) (k : F I=0) (n : u^2+v^2≠0) (j : LineFlex.Flex F x y u v) :
    ¬AlgebraicOver (base F x y).subtype (vel I u v) := by
  intro z
  let A:=base F x y
  have p:=PhaseBase.fixed z
  have q : bar I u v∈A:=by
    have t:=A.div_mem (size_mem m) p
    rwa [←pair i,mul_div_cancel_left₀ _ (speeds i n).1] at t
  have a : u∈A:=by simpa only [first] using A.add_mem p q
  have b : v∈A:=by simpa only [second i] using A.mul_mem (constant x y k) (A.sub_mem q p)
  obtain ⟨W,l,c,w,y,g⟩:=j
  exact g.elim (fun t=>t (a W ⟨l,c,w,y⟩)) (fun t=>t (b W ⟨l,c,w,y⟩))

end
end Three.PhaseCircle
