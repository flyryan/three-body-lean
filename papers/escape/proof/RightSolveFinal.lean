import RightSolveEquilibrium

/-! The only remaining case has equal tip masses and vanishing weight. -/
namespace Three.RightSolve
noncomputable section
open Three RatioLocal RightMass
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {g : E}


theorem unique [CharZero E] (u : Allowed a h)
    (i : -(r+1)*(w+2)+x=0)
    (j : 4*r^2-(r+5)*x+8*r-2*w^2-2*w+4=0) (k : (r-2*w-3)*x=0)
    (l : SpaceRows.condition (RightPlus.positive a h) r w x=0) :
    r=0 ∧ w= -2 ∧ x=0 ∧ 2*a=3 ∧ 4*h-5≠0 := by
  simp only [SpaceRows.condition,RightPlus.positive] at l
  rcases stationary i j k with ⟨rfl,t⟩|⟨rfl,rfl,t⟩
  · rcases t with ⟨rfl,v⟩|⟨rfl,v⟩
    · rcases v with rfl|rfl
      · exfalso
        apply (by norm_num : (45:E)≠0)
        linear_combination l
      have e:2*a=3:=by linear_combination -l/3
      exact ⟨rfl,rfl,rfl,e,u.last e⟩
    exfalso
    apply u.three
    rcases v with rfl|rfl
    · linear_combination -l/20
    linear_combination -l/35
  exfalso
  rcases t with rfl|rfl|rfl
  · apply u.first
    linear_combination l
  · apply u.third
    linear_combination l
  apply u.second
  linear_combination l

end
end Three.RightSolve
