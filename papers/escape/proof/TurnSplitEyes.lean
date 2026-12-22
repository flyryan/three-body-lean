import TurnWholeFinal

/-! A list of permitted local observations, indexed by angular places. -/
namespace Three.TurnSplit
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point K E}
  {φ : K[X] →+* E} {x y G w : E} {a b : K} {F : Point K E → Prop}


def unit (P : Point K E) (w : E) := w∈P.S ∧ w⁻¹∈P.S

structure Positions (φ : K[X] →+* E) (F : Point K E → Prop) (w G : E) : Prop where
  low : ∃ P, F P ∧ P.i=φ.comp C ∧ Value P w 0 ∧ G∈P.S
  high : ∃ Q, F Q ∧ Q.i=φ.comp C ∧ unit Q w ∧ G∉Q.S
  reach : ∀ p:K[X],∀ j:Prime p,G∉atPrime φ j →
    ∃ Q, F Q ∧ Q.i=φ.comp C ∧ unit Q w ∧ Q.S=atPrime φ j
  far : bounded φ G

theorem regular (s : P.i=φ.comp C) (b : K) : φ (C b)∈P.S := by
  have h:=P.constant b
  rwa [s,RingHom.comp_apply] at h

theorem scaled (v : Positions φ F w G) (n : a≠0) :
    Positions φ F w (φ (C a)*G) := by
  obtain ⟨P,i,f,k,m⟩:=v.low
  obtain ⟨Q,j,g,l,q⟩:=v.high
  obtain ⟨c,u⟩:=v.far
  refine ⟨⟨P,i,f,k,P.S.mul_mem (regular f a) m⟩,⟨Q,j,g,l,?_⟩,?_,⟨_,(limit.scalar φ a).mul u⟩⟩
  · intro h
    have z:=Q.S.mul_mem (regular g a⁻¹) h
    rw [←mul_assoc,←map_mul,←map_mul,inv_mul_cancel₀ n,map_one,map_one,one_mul] at z
    exact q z
  intro p b e
  exact v.reach p b (fun j=>e ((atPrime φ b).mul_mem (image _ _ _) j))

end
end Three.TurnSplit
