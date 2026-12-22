import TurnProjectSpot

/-! Add a smooth perturbation to the pole over a critical point. -/
namespace Three.TurnProject
noncomputable section
open TurnCritical IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E}
  {δ : K → K} {D Z : E → E} {A H F U L g u x y : E} {S : Subring E}
  {N : ℕ} {c : ℕ → E} {a b : K} {p : Point K E}


omit [CharZero E] in
theorem shift_simple (v : Local S u) (f : Simple S u F) (k : H-F∈S) :
    Simple S u H := by
  have b : u*H∈S := by
    convert S.add_mem (S.mul_mem v.reg k) f.value using 1
    ring
  have t : ¬Multiple S u (u*H) := by
    intro q
    apply v.impossible _ f.inv (mul_ne_zero v.ne f.ne)
    have j : Multiple S u (u*(H-F)):=⟨_,k,rfl⟩
    convert q.minus j using 1
    ring
  exact ⟨fun e=>t ⟨0,S.zero_mem,by rw [e]⟩,b,(v.decide b).resolve_right t⟩

omit [CharZero K] [CharZero E] in
theorem shift (m : IsoResidue.Branch p.S p.u A F D Z)
    (j : Z p.u=0) (i : Value p (D A*F) a)
    (k : H-F∈p.S) (e : A*H-U∈p.S) (v : H+Z H∈p.S) (w : U+Z U∈p.S) :
    Spot p D Z A H U F a := by
  have y:=Value.small.mpr ((at_regular m.pole m.toLocal m.critical).times k)
  have h : Value p (D A*H) a := by
    have b:=i.add y
    rw [add_zero] at b
    convert b using 1
    ring
  exact ⟨⟨⟨m.toLocal,m.step,m.stableD,m.stableZ,m.ori,m.neA,m.invA,
    shift_simple m.toLocal m.pole k,h.reg⟩,e,v,w⟩,j,h,k⟩

end
end Three.TurnProject
