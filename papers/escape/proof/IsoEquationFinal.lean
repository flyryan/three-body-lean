import IsoEquationPoles

/-! A single rational average of actual solutions of the scalar equation is impossible. -/
namespace Three.IsoEquation
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoEnds LineBranch LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


theorem bounded [CharZero K] [CharZero E] (c : Charts i D R)
    (s : ∀ t, Sol D R (F t) (i e)) : IsoMean.Bounded i R (avg F) := by
  intro y h
  obtain ⟨P,eq,u⟩ := c.place y
  have a : D (R-i y)=1 := by rw [c.law.sub,c.step,c.fixed,sub_zero]
  subst i
  refine ⟨P,rfl,Value.small.mp u.vanish,LineAverage.regular (fun t => ?_)⟩
  exact regular h c.law a u rfl (s t)

theorem no_average [CharZero K] [CharZero E] [IsAlgClosed K] {a : ℝ} {k : ℝ →+* K}
    (p : 0<a) (c : Charts i D R) (s : ∀ t, Sol D R (F t) (i (k a)))
    (m : Param i R j) (r : avg F∈j.fieldRange) : False := by
  obtain ⟨P,h,u⟩ := c.place 0
  rw [map_zero,sub_zero] at u
  obtain ⟨Q,b,v⟩ := c.back
  subst i
  refine IsoMean.impossible (k:=k) p u v b ?_ ?_ m r (bounded c s)
  · exact fun t => small _ c.law c.step (s t)
  intro t
  apply large _ c.law c.step u.nz
  rw [b]
  exact s t

end
end Three.IsoEquation
