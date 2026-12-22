import TurnChartRows

/-! An all-degree obstruction expressed solely in the original two-variable coordinates. -/
namespace Three.TurnChart
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h b σ : FieldOf K} {A H U q W F x : E} {N : ℕ} {c : ℕ → E}


theorem impossible {a : FieldOf K}
    (t : LineField.Chart φ D Z δ) (s : IsoDerivative.Scale K δ)
    (o : Conditions φ D Z A F) (a₀ : Z A=0) (an : A≠0) (qn : q≠0)
    (hn : δ h=0) (bn : b≠0) (k : q^2*W=φ (C b)) (l : Z F= -F) (v : Z W= -2*W)
    (e : IsoResidue.along D Z A (φ (C h)+F+W) = -D U) (p : Support φ A F (φ (C h)+F+W))
    (m : Spot (place t 1) D Z A (φ (C h)+F+W) U F a)
    (y : Spot (place t (-1)) D Z A (φ (C h)+F+W) U F (-a))
    (g : TurnSplit.Positions φ (reads_zero φ Z A (c N)) (q*radius φ) (q*(radius φ*F)))
    (x : a≠0) (n : 0<N)
    (r : Recurrence D (IsoResidue.along D Z A) (φ (C h)+F+W) N c) : False := by
  obtain ⟨ψ,d,hb⟩:=TurnField.transpose t s
  obtain ⟨h',g',b',w⟩:=chart hb a₀ an qn hn bn k l v g
  have dh : Z (φ (C h))=0:=by rw [(t.value h).2,hn,map_zero,map_zero]
  exact TurnTest.impossible hb o (potential t.dy dh l v) e p m y w x n r

end
end Three.TurnChart
