import TurnEnergyTwo

/-! Every nonconstant energy numerator is either irreducible or an explicit pair of linear factors. -/
namespace Three.TurnEnergy
noncomputable section
open TurnField TurnRead TurnProject TurnThree LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p q w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


def curve (h g b : K) := C h * X^2 + C g * X + C b

theorem cover (h g b : K) (n : g≠0) :
    Irreducible (curve h g b) ∨
      (h≠0 ∧ ∃ s r : K, h*(s+r)= -g ∧ h*(s*r)=b ∧ curve h g b=C h*(X-C s)*(X-C r)) := by
  by_cases v : h=0
  · left
    rw [curve,v,map_zero,zero_mul,zero_add]
    exact irreducible_of_degree_eq_one (degree_linear n)
  by_cases k : ∀ x, ¬ IsRoot (curve h g b) x
  · left
    apply irreducible_of_degree_le_three_of_not_isRoot _ k
    rw [curve,natDegree_quadratic v]
    decide
  obtain ⟨s,e⟩:=not_forall_not.mp k
  change eval s (curve h g b)=0 at e
  rw [curve,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C] at e
  let r:K:=-g/h-s
  have f : h*(s+r)= -g := by dsimp [r];field_simp;ring
  have u : h*(s*r)=b := by linear_combination s*f-e
  refine Or.inr ⟨v,s,r,f,u,?_⟩
  have d := congrArg C f
  simp only [map_mul,map_add,map_neg] at d
  rw [curve,←u,map_mul,map_mul]
  linear_combination X*d

end
end Three.TurnEnergy
