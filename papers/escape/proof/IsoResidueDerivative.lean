import IsoResidueTransport

/-! The exact derivative whose two simple-pole tests will conflict. -/
namespace Three.IsoResidue
noncomputable section
open LinePole LogPole
variable {E : Type*} [Field E] [CharZero E] {D Z : E → E} {S : Subring E}
  {A F h L X u P Q J R B : E} {N : ℕ} {c : ℕ → E}


def primitive2 (A F h P Q : E) (n : E) :=
  2*Q-P*P+4*P*(A*F)-2*h*A*P-3*n*(A*F)*(A*F)

omit [CharZero E] in
lemma derivative (d : Law D) (z : Law Z) (da : Z A=0) (e : D h=0)
    (f : Z F = -F) (k : D L = X) (δ : P=L+(N:E)*(A*F))
    (v : D Q=(X+((N:E)-2)*D (A*F))*P - (h+F)*along D Z A P) :
    D (primitive2 A F h P Q (N:E)) =
      2*(A*F*(3*X+(N:E)*(D A*F)) - (D A*h+D A*F)*Z L - h*D A*L) := by
  have dp : D P=X+(N:E)*D (A*F) := by
    rw [δ,d.add,k,prodD d (N:E),LineField.number d,zero_mul,zero_add]
  have zp : Z P=Z L-(N:E)*(A*F) := by
    rw [δ,z.add,prodD z (N:E),LineField.number z,prodD z A,da,f]; ring
  have n2 : D 2=0 := by simpa using (LineField.number d 2)
  have n3 : D 3=0 := by simpa using (LineField.number d 3)
  have n4 : D 4=0 := by simpa using (LineField.number d 4)
  unfold primitive2
  simp only [d.sub,d.add,prodD d,n2,n3,n4,e,LineField.number d,dp,v,along,zp]
  rw [δ]
  ring

omit [CharZero E] in
theorem leading (d : Law D) (z : Law Z) (da : Z A=0) (e : D h=0)
    (j : Z h=0) (f : Z F = -F) (w : h+F≠0)
    (r : Recurrence D (along D Z A) (h+F) N c) (k : 0<N) :
    ∃ L R, D L = cofactor (along D Z A) (h+F) N c ∧
       D R = 2*(A*F*(3*D L+(N:E)*(D A*F)) - (D A*h+D A*F)*Z L - h*D A*L) := by
  let P := (h+F)*c 1
  refine ⟨P-(N:E)*(A*F),primitive2 A F h P ((h+F)^2*c 2) N,primitive d z e j f w r,?_⟩
  apply derivative d z da e f rfl (by ring)
  rw [LinePole.second d (law d z) w r k,transport d z e j f]
  unfold P
  rw [primitive d z e j f w r]
  ring

end
end Three.IsoResidue
