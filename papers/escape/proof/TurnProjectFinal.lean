import TurnProjectShift

/-! No monic velocity recurrence with separated scaling derivative. -/
namespace Three.TurnProject
noncomputable section
open TurnCritical IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E}
  {δ : K → K} {D Z : E → E} {A H F U L g u x y : E} {S : Subring E}
  {N : ℕ} {c : ℕ → E} {a b : K} {p : Point K E}


def Separated (D Z : E → E) (A x : E) :=
  ∃ b,D b=0 ∧ Z (ratio (IsoResidue.along D Z A) x)=D A*b

theorem impossible (t : LineField.Chart φ D Z δ) (o : Conditions φ D Z A F)
    (w : ∀ x,D (Z x)=Z (D x)) (f : project Z H=F) (u : Z A=0)
    (e : IsoResidue.along D Z A H = -D U) (s : Support φ A F H)
    (m : Spot (place t 1) D Z A H U F a) (q : Spot (place t (-1)) D Z A H U F (-a))
    (x : a≠0) (n : 0<N) (r : Recurrence D (IsoResidue.along D Z A) H N c)
    (v : Separated D Z A (c N)) : False := by
  obtain ⟨b,d,y⟩:=v
  obtain ⟨k,rfl⟩:=LineField.constant t d
  have z : Z (D A)=0:=by rw [←w,u,t.dx.zero]
  have j:k=0:=m.local_data.force t.dx t.dy m.at_rest z e r n m.residue x
    (b:=k) y
  rw [j,map_zero,map_zero,mul_zero] at y
  have l:=TurnCritical.first t.dx t.dy m.local_data.pole.ne e r
  have h : Z (TurnCritical.last D Z A N c)=0:=y
  have a₁:=projected t.dx t.dy w f l h
  obtain ⟨k₁,b₁,b₂⟩:=equal t o s r a₁
  have i:=m.read t.dx t.dy e r n b₁
  have g:=q.read t.dx t.dy e r n b₂
  apply mul_ne_zero (Nat.cast_ne_zero.mpr n.ne' : (N:K)≠0) x
  linear_combination (i-g)/2

end
end Three.TurnProject
