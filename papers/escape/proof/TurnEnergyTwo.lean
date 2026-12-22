import TurnEnergyFactor

/-! One affine scale factor for each of two readings. -/
namespace Three.TurnEnergy
noncomputable section
open TurnField TurnRead TurnProject TurnThree LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p q w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


theorem paired {h s r : FieldOf K} (t : Board φ ψ D Z δ d) (z : Z A=0) (n : h≠0)
    (u : w=C h*(X-C s)*(X-C r))
    (i : Value P (ratio Z (ψ (X-C s))) 0) (j : Value Q (ratio Z (ψ (X-C s))) 1)
    (k : Value R (ratio Z (ψ (X-C s))) 0)
    (i' : Value P (ratio Z (ψ (X-C r))) 0) (j' : Value Q (ratio Z (ψ (X-C r))) 0)
    (k' : Value R (ratio Z (ψ (X-C r))) 1) :
    EnergyTest φ ψ D Z A P Q R w := by
  refine ⟨signal D Z A (ψ (X-C s)),signal D Z A (ψ (X-C r)),?_⟩
  intro p l _ b
  rw [u] at b
  rcases l.dvd_or_dvd b with b|b
  · rcases l.dvd_or_dvd b with g|g
    · exact (l.not_isUnit (isUnit_of_dvd_unit g ((isUnit_iff_ne_zero.mpr n).map C))).elim
    exact associate t z (prime_X_sub_C s).irreducible (first t.original.dx i j k) l g
  exact associate t z (prime_X_sub_C r).irreducible (second t.original.dx i' j' k') l b

theorem translate {s : FieldOf K} (t : Board φ ψ D Z δ d) :
    ratio Z (ψ (X-C s))=ψ X/(ψ X-ψ (C s)) := by
  rw [ratio,map_sub,t.other.scale.sub,t.other.change,t.other.fixed,sub_zero]

end
end Three.TurnEnergy
