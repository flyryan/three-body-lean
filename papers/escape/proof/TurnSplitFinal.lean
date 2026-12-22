import TurnSplitPlaces

/-! Read each affine scale factor at three actual places. -/
namespace Three.TurnSplit
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h g b r s : FieldOf K} {q A : E} {F : Point (FieldOf K) E → Prop}


omit [CharZero K] [CharZero E] in
theorem affine (t : Board φ ψ D Z δ d) (n : q≠0) (s : FieldOf K) :
    ratio Z (ψ (X-C s)) = (q*ψ X)/(q*ψ X - q*ψ (C s)) := by
  rw [translate t,←mul_sub,mul_div_mul_left _ _ n]

theorem split (t : Board φ ψ D Z δ d) (z : Z A=0) (n : q≠0)
    (m : Positions φ F (q*ψ X) (q*ψ (C g))) (l : h≠0)
    (u : curve h g b=C h*(X-C s)*(X-C r)) (a k : FieldOf K) (an : a≠0)
    (j : q*ψ (C s)*(q*ψ (C r))≠0) (w : q*ψ (C s)*(q*ψ (C r))=φ (C k))
    (v : q*ψ (C s)+q*ψ (C r)=φ (C a)*(q*ψ (C g))) :
    ∃ P Q R, F P ∧ F Q ∧ F R ∧ EnergyTest φ ψ D Z A P Q R (curve h g b) := by
  obtain ⟨P,Q,R,i,b,c,e,o,t',e',o',v'⟩:=readings t.original.toParameter m
    (mul_ne_zero n t.other.nz) an j w v
  refine ⟨P,Q,R,i,b,c,paired t z l u ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals rwa [affine t n]

end
end Three.TurnSplit
