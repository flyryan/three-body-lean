import IsoAlgebraConjugate

/-! One algebraic solution would provide a Galois list with a rational mean. -/
namespace Three.IsoAlgebra
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineBranch LineAverage LinePolynomial LineChart LineConjugates IsoEquation
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {i : K →+* E} {j : FieldOf K →+* E} {a : ℝ} {k : ℝ →+* K}


open LineAdjoin

theorem transcendental [IsAlgClosed K] [IsAlgClosed E] (p : 0<a)
    (m : Param i R j) (l : Law D) (d : D R=1) (f : ∀ c, D (i c)=0)
    (s : Sol D R b (i (k a))) : ¬ AlgebraicOver j.fieldRange.subtype b := by
  rintro ⟨q,n,g⟩
  have y : IsAlgebraic j.fieldRange b := ⟨q,n,by rw [Polynomial.aeval_def];exact g⟩
  obtain ⟨S,t,w,h⟩ := LineAdjoin.split y
  obtain ⟨U,u,o,j₀,c⟩ := LineAdjoin.restrict S m l d f
  apply IsoAlgebra.impossible (k:=k) (b:=⟨b,h⟩) p (base S) (parameter S) u o j₀
  rw [←mapped (embedding S) (fun x => (c x).symm)]
  simp only [RingHom.comp_apply,constant_eq S m,coordinate_eq S m]
  exact s

theorem vary [IsAlgClosed K] [IsAlgClosed E] (p : 0<a)
    (l : Law D) (d : D R=1) (f : ∀ c, D (i c)=0)
    (s : Sol D R b (i (k a))) :
    ∃ W, Law W ∧ (∀ c, W (i c)=0) ∧ W R=0 ∧ W b=1 := by
  obtain ⟨j,m⟩ := LinePlaces.variable_map l d f
  obtain ⟨W,q,y,v⟩ := LineKinetic.vary (transcendental p m l d f s)
  exact ⟨W,q,fun c => y ⟨_,⟨_,m.base c⟩⟩,y ⟨_,⟨_,m.var⟩⟩,v⟩

end
end Three.IsoAlgebra
