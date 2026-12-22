import TurnThreeFinal

/-! Interpret the two possible single-factor readings. -/
namespace Three.TurnEnergy
noncomputable section
open TurnField TurnRead TurnProject TurnThree LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q R : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z Y : E → E} {d δ : FieldOf K → FieldOf K}
  {p q w : (FieldOf K)[X]} {x y A H L e f : E} {a b c : K}


def signal (D Z : E → E) (A x : E) := Z (ratio (IsoResidue.along D Z A) x)

theorem first (l : Law D) (i : Value P (ratio Z x) 0) (j : Value Q (ratio Z x) 1)
    (k : Value R (ratio Z x) 0) : Interp φ D Z A P Q R (signal D Z A x) f x := by
  exact ⟨0,1,0,0,l.zero,at_zero i,at_one j,at_zero k,
    by rw [sub_zero,sub_zero,map_one,map_zero,zero_mul,mul_zero,one_mul,zero_add,add_zero]; rfl⟩

theorem second (l : Law D) (i : Value P (ratio Z y) 0) (j : Value Q (ratio Z y) 0)
    (k : Value R (ratio Z y) 1) : Interp φ D Z A P Q R e (signal D Z A y) y := by
  exact ⟨0,0,1,0,l.zero,at_zero i,at_zero j,at_one k,
    by rw [sub_zero,sub_zero,map_one,map_zero,zero_mul,mul_zero,one_mul,zero_add,zero_add]; rfl⟩

theorem only (l : Law D) (i : Value P (ratio Z x) 0) (j : Value Q (ratio Z x) 1) :
    Interp φ D Z A P Q Q (signal D Z A x) 0 x := by
  exact ⟨0,1,1,0,l.zero,at_zero i,at_one j,at_one j,
    by rw [sub_zero,map_one,one_mul,mul_zero,one_mul,zero_add,add_zero]; rfl⟩

end
end Three.TurnEnergy
