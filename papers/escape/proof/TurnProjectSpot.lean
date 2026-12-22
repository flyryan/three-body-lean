import TurnProjectEven

/-! Transfer the projected cofactor value back to the full energy. -/
namespace Three.TurnProject
noncomputable section
open TurnCritical IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E}
  {δ : K → K} {D Z : E → E} {A H F U L g u x y : E} {S : Subring E}
  {N : ℕ} {c : ℕ → E} {a b : K} {p : Point K E}


structure Spot (p : Point K E) (D Z : E → E) (A H U F : E) (a : K) : Prop where
  local_data : TurnCritical.End p.S p.u A H U D Z
  at_rest : Z p.u=0
  residue : Value p (D A*H) a
  regular : H-F∈p.S

omit [CharZero K] in
theorem Spot.read (v : Spot p D Z A H U F a)
    (d : Law D) (z : Law Z) (e : IsoResidue.along D Z A H = -D U)
    (r : Recurrence D (IsoResidue.along D Z A) H N c) (n : 0<N)
    (l : Value p (F*TurnCritical.last D Z A N c) b) :
    3*b+(N:K)*a=0 := by
  have m:=v.local_data
  have i:=v.at_rest
  have y:=TurnCritical.first d z m.pole.ne e r
  have q : H*TurnCritical.last D Z A N c∈p.S:=
    LinePole.remove (m.cross d z i) m.pole r y
  have j:=Value.small.mpr ((m.small q).times v.regular)
  apply m.reading d z i e r n v.residue
  have u:=l.add j
  rw [add_zero] at u
  convert u using 1
  ring

omit [CharZero E] in
theorem at_regular (j : Simple S u H) (m : Local S u)
    (f : x*H∈S) : Multiple S u x := by
  have e:=m.ne
  have n:=j.ne
  refine ⟨_,S.mul_mem f j.inv,?_⟩
  field_simp

end
end Three.TurnProject
