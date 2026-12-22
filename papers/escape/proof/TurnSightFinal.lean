import TurnSightValue

/-! Any eligible polar location supplies both parts of the required observation. -/
namespace Three.TurnSight
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : (FieldOf K)[X] →+* E} {D Z : E → E} {δ : FieldOf K → FieldOf K} 
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : FieldOf K}


variable (t : LineField.Chart φ D Z δ) (l : IsoDerivative.Scale K δ)
include t l

theorem observation (m : Axis δ a b h u v r s σ B w)
    (o : Recurrence D (IsoResidue.along D Z (IsoCover.base φ a b)) H N c)
    {i : FieldOf K} (n : i≠0) (f : δ i=0) (k : IsoCover.read a b i≠0)
    (p : H∉(place t i).S) :
    TurnTest.reads_zero φ Z (IsoCover.base φ a b) (c N) (place t i) := by
  have e:δ (IsoCover.read a b i)=0:=by
    rw [IsoCover.read,t.dz.add,prodD t.dz,m.da,m.db,t.dz.add,
      LineResidue.inv t.dz n,f,neg_zero,zero_mul,zero_mul,add_zero,mul_zero,zero_add,zero_add]
  obtain ⟨c',d⟩:=TurnChart.constant l e
  have j:=(IsoCover.at_base t n a b)
  rw [d] at j k
  exact ⟨⟨rfl,c',fun y=>k (by rw [y,map_zero]),j⟩,vanishing t m o n f
    (by rwa [d]) p⟩

theorem first (m : Axis δ a b h u v r s σ B w)
    (o : Recurrence D (IsoResidue.along D Z (IsoCover.base φ a b))
      (full φ (IsoCover.base φ a b) (IsoCover.field φ u v r s) h σ B) N c) :
    TurnTest.reads_zero φ Z (IsoCover.base φ a b) (c N) (place t w) :=
  observation t l m o m.point m.still (by rw [m.root];exact m.mark) (low t m)

end
end Three.TurnSight
