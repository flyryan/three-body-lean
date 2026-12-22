import TurnSplitEyes

/-! Read the vanishing root and its pole partner in either order. -/
namespace Three.TurnSplit
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point K E}
  {φ : K[X] →+* E} {x y G w : E} {a b : K} {F : Point K E → Prop}


theorem choose [CharZero K] [CharZero E] (t : Parameter φ) (v : Positions φ F w (x+y)) (l : w≠0)
    (n : x≠0) (r : x*y=φ (C b)) :
    ∃ Q,F Q ∧ Value Q (w/(w-x)) 0 ∧ Value Q (w/(w-y)) 1 := by
  obtain ⟨P,_,f,_,m⟩:=v.high
  obtain ⟨p,j,o⟩:=TurnRoot.finite_pole t v.far n r (regular f) m
  have k:=TurnRoot.transfers (local_at t j) (r.symm ▸ image φ j (C b) : x*y ∈ atPrime φ j) o
  obtain ⟨Q,i,g,⟨u,d⟩,a⟩:=v.reach p j k
  rw [←a] at o
  have e:=TurnRoot.partner Q.loc (show x*y∈Q.S by rw [r];exact regular g _) o
  exact ⟨Q,i,TurnRoot.pole o u,TurnRoot.absent l d (Value.small.mpr e)⟩

theorem low (v : Positions φ F w (x+y)) (n : x*y≠0) (r : x*y=φ (C b)) :
    ∃ P,F P ∧ Value P (w/(w-x)) 0 ∧ Value P (w/(w-y)) 0 := by
  obtain ⟨P,i,f,k,m⟩:=v.low
  have l : (x*y)⁻¹∈P.S := by
    rw [r,show φ (C b)=(φ.comp C) b from rfl,←map_inv₀]
    exact regular f _
  have e : x*y∈P.S:=by rw [r];exact regular f _
  refine ⟨P,i,TurnRoot.base (left_ne_zero_of_mul n) n l m e k,?_⟩
  rw [mul_comm] at n l e
  rw [add_comm] at m
  exact TurnRoot.base (left_ne_zero_of_mul n) n l m e k

end
end Three.TurnSplit
