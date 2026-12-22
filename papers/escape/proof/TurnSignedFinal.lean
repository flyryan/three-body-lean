import TurnSignedData

/-! For either rotating axis a transported velocity ratio is transcendental. -/
namespace Three.TurnSigned
noncomputable section
open TurnField TurnAxis IsoParameters IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : (LineChart.FieldOf K)[X] →+* E} {D Z : E → E} {δ : LineChart.FieldOf K → LineChart.FieldOf K}
  {k j h I B r s σ : LineChart.FieldOf K} {N : ℕ} {c : ℕ → E}

variable (t : LineField.Chart φ D Z δ) (v : IsoDerivative.Scale K δ)
  (g : Input δ k j h r s) (sq : I^2= -1) (f : δ I=0) (o : σ= -1 ∨ σ=1)
  (m : B≠0) (l : δ B= -2*B)
include t v g sq f o m l


theorem impossible (n : 0<N) :
    ¬Recurrence D (IsoResidue.along D Z (coordinate φ k j)) (total φ k j h r s σ B) N c := by
  obtain ⟨w,z⟩:=data g t.dz sq f o m l
  rw [total,expression t.inj g.toShape]
  exact TurnCover.impossible t v z n

theorem transcendence {L : Type*} [Field L] {i : E →+* L} {F : L → L} {x : L}
    (n : x≠0)
    (u : LineMinimal.Transport i D (IsoResidue.along D Z (coordinate φ k j))
      F x (total φ k j h r s σ B)) : ¬ AlgebraicOver i x := by
  intro e
  obtain ⟨j,y,c,z⟩:=LineMinimal.recurrence t.dx (IsoResidue.law t.dx t.dy) u n e
  exact impossible t v g sq f o m l y z

end
end Three.TurnSigned
