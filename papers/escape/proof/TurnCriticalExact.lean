import TurnPoleFinal

/-! An exact derivative for arbitrary potentials carrying a primitive in the second direction. -/
namespace Three.TurnCritical
noncomputable section
open LogPole LinePole IsoResidue
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E}
  {u A H U L P Q B x y w : E} {N : ℕ} {c : ℕ → E}


def expr (n U J P Q : E) :=
  2*Q-P^2+4*U*P-2*J*P-3*n*U^2

def last (D Z : E → E) (A : E) (N : ℕ) (c : ℕ → E) :=
  ratio (IsoResidue.along D Z A) (c N)

omit [CharZero E] in
theorem first (d : Law D) (z : Law Z) (h : H≠0) (a : IsoResidue.along D Z A H = -D U)
    (r : Recurrence D (IsoResidue.along D Z A) H N c) :
    D (H*c 1-(N:E)*U)=H*last D Z A N c := by
  rw [d.sub,LinePole.first d (law d z) h r,a,prodD d (N:E),LineField.number d]
  rw [cofactor,last]
  ring

omit [CharZero E] in
theorem relation (d : Law D) (a : IsoResidue.along D Z A H = -D U) :
    D (A*H-U) = D A*(H+Z H) := by
  rw [d.sub,prodD d]
  unfold IsoResidue.along at a
  linear_combination -a

omit [CharZero E] in
theorem second (d : Law D) (z : Law Z) (a : IsoResidue.along D Z A H = -D U)
    (w : P=L+(N:E)*U) (b : D L=B)
    (q : D Q=(B+((N:E)-2)*D U)*P-H*IsoResidue.along D Z A P) :
    D (expr N U (A*H-U) P Q) =
      2*(U*(3*B+(N:E)*(D A*H)) - (H+Z H)*(D A*P) -
         (D A*H)*(Z L+(N:E)*(Z U+U))) := by
  have dp : D P=B+(N:E)*D U := by
    rw [w,d.add,b,prodD d (N:E),LineField.number d,zero_mul,zero_add]
  have zp : Z P=Z L+(N:E)*Z U := by
    rw [w,z.add,prodD z (N:E),LineField.number z,zero_mul,zero_add]
  have a₂ : D 2=0 := by simpa using (LineField.number d 2)
  have a₃ : D 3=0 := by simpa using (LineField.number d 3)
  have a₄ : D 4=0 := by simpa using (LineField.number d 4)
  unfold expr
  have e := relation d a
  generalize j : A*H-U = J at e ⊢
  simp only [d.sub,d.add,prodD d,powerD d,a₂,a₃,a₄,LineField.number d,dp,q,IsoResidue.along,zp,e]
  rw [←j]
  ring

end
end Three.TurnCritical
