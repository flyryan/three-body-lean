import IsoMeanBranch

/-! All finite directions and the leading infinity value force one rational form. -/
namespace Three.IsoMean
noncomputable section
open LineValue LineTame IsoRead IsoEnds LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n d : ℕ}
  {P Q : LineValue.Point K E} {G H : E → E}
  {R z x : E} {e l A B C D X Y : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


def Bounded (i : K →+* E) (R x : E) :=
  ∀ t : K, t≠0 → ∃ P : LineValue.Point K E, P.i=i ∧ Value P R t ∧ x ∈ P.S

omit [CharZero K] [CharZero E] in
theorem peel (u : Data P H R) (m : Bounded P.i R x)
    (v : Value P ((R*x-P.i l)/R) X) :
    FiniteAt P.i R (x-P.i l/R) := by
  intro t
  by_cases h : t=0
  · subst t
    rw [sub_div,mul_div_cancel_left₀ _ u.nz] at v
    exact ⟨P,rfl,u.vanish,v.reg⟩
  obtain ⟨Q,d,f,g⟩:=m t h
  refine ⟨Q,d,f,Q.S.sub_mem g ?_⟩
  rw [←d]
  exact ((Q.const _).div f h).reg

omit [CharZero K] [CharZero E] in
theorem shape [IsAlgClosed K] (u : Data P H R) (v : Data Q G R⁻¹)
    (c : Q.i=P.i) (m : Param P.i R j) (r : x∈j.fieldRange)
    (o : Bounded P.i R x) (p : Value P ((R*x-P.i l)/R) X)
    (q : Value Q (R⁻¹^2*x) 2) :
    ∃ A C : K, x=P.i 2*R^2+P.i A*R+P.i C+P.i l/R := by
  have a : x-P.i l/R ∈ j.fieldRange :=
    j.fieldRange.sub_mem r (j.fieldRange.div_mem ⟨_,m.base l⟩ ⟨_,m.var⟩)
  have b : Value Q (R⁻¹^2*(x-P.i l/R)) 2 := by
    rw [mul_sub,div_eq_mul_inv,←c]
    simpa only [mul_zero,sub_zero] using
      q.sub ((v.vanish.pow 2).mul ((Q.const l).mul v.vanish))
  obtain ⟨A,C,t⟩ := m.leading u.nz c v.vanish a (peel u o p) b
  exact ⟨A,C,sub_eq_iff_eq_add.mp t⟩

end
end Three.IsoMean
