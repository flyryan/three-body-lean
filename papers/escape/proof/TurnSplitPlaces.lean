import TurnSplitChoose

/-! Two scaled roots exhibit the three required patterns. -/
namespace Three.TurnSplit
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point K E}
  {φ : K[X] →+* E} {x y G w : E} {a b : K} {F : Point K E → Prop}


theorem readings [CharZero K] [CharZero E] (t : Parameter φ) (v : Positions φ F w G)
    (l : w≠0) (n : a≠0) (j : x*y≠0) (r : x*y=φ (C b)) (s : x+y=φ (C a)*G) :
    ∃ P Q R, F P ∧ F Q ∧ F R ∧
      Value P (w/(w-x)) 0 ∧ Value Q (w/(w-x)) 1 ∧ Value R (w/(w-x)) 0 ∧
      Value P (w/(w-y)) 0 ∧ Value Q (w/(w-y)) 0 ∧ Value R (w/(w-y)) 1 := by
  have m:=scaled v n
  rw [←s] at m
  obtain ⟨P,i,f,k⟩:=low m j r
  obtain ⟨R,o,g,h⟩:=choose t m l (left_ne_zero_of_mul j) r
  rw [add_comm] at m
  rw [mul_comm] at j r
  obtain ⟨Q,p,u,b⟩:=choose t m l (left_ne_zero_of_mul j) r
  exact ⟨P,Q,R,i,p,o,f,b,g,k,u,h⟩

end
end Three.TurnSplit
