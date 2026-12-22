import TurnThreeSites

/-! Vanishing at three angular places forces separation if the energy factors interpolate. -/
namespace Three.TurnThree
noncomputable section
open TurnField TurnRead TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


def EnergyTest (φ ψ : (FieldOf K)[X] →+* E) (D Z : E → E) (A : E)
    (P Q R : Point (FieldOf K) E) (w : (FieldOf K)[X]) :=
  ∃ e f : E, ∀ p : (FieldOf K)[X],Prime p → p.Monic → p ∣ w →
    Interp φ D Z A P Q R e f (ψ p)

theorem separate [CharZero K] [CharZero E] (t : Board φ ψ D Z δ d) (z : Z A=0)
    (u : Sites φ A P Q R) (n : A≠0) (h : H≠0) (g : H*(ψ X)^2=ψ w)
    (l : EnergyTest φ ψ D Z A P Q R w) (r : x≠0)
    (v : D L=H*ratio (IsoResidue.along D Z A) x)
    (i : Value P (ratio Z x) 0) (j : Value Q (ratio Z x) 0) (k : Value R (ratio Z x) 0) :
    Separated D Z A x := by
  obtain ⟨e,f,test⟩:=l
  obtain ⟨a,s⟩:=t.other.restrict z
  have an : a≠0:=fun y=>n (by rw [s,y,map_zero,map_zero])
  have mem : A ∈ ψ.range:=⟨C a,s.symm⟩
  apply Interp.finish (φ:=φ) (e:=e) (f:=f) _ i j k
  apply TurnPrime.classify t.other mem h g (closure t z) _ r v
  intro p l m o
  rw [s] at o
  rcases TurnMonic.choice t.other (TurnField.commute t.original) l m an o with b|b
  · exact test p l m b
  rw [←s] at b
  exact general t z u m b

end
end Three.TurnThree
