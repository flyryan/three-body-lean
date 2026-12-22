import TurnSizeRecover

/-! An algebraic inverse size would give both coordinates in a single splitting field. -/
namespace Three.TurnSize
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}


theorem transcendental [IsAlgClosed K] [IsAlgClosed E] (k : ℝ →+* K) (l : 0<α)
    (g : k α*(γ-1)=8) (t : TurnAway.Axis T S) (m : Param i R j)
    (f : ∀ c,D (i c)=0)
    (s : TurnShape.System D R w β (i (k α)) (i γ) (i T) (i S) (i h))
    (n : metric (i γ) R (sizeRate D R w)≠0) : ¬AlgebraicOver j.fieldRange.subtype w := by
  rintro ⟨q,nq,v⟩
  have y : IsAlgebraic j.fieldRange w := ⟨q,nq,by rw [Polynomial.aeval_def];exact v⟩
  obtain ⟨A,r,z,w₀⟩:=LineAdjoin.split y
  obtain ⟨U,u,_,j₀,c⟩:=LineAdjoin.restrict A m s.law s.step f
  let i₀ := (localMap A).comp (LineChart.scalar K)
  let b₀ := recover U (localMap A (LineChart.coordinate K)) (⟨w,w₀⟩:A)
    (i₀ (k α)) (i₀ γ) (i₀ T) (i₀ S) (i₀ h)
  apply TurnGalois.impossible (β:=b₀) (h:=h) (w:=⟨w,w₀⟩) k l g t (base A) (parameter A) j₀
  rw [←TurnGalois.mapped (embedding A) u s.law (fun x=>(c x).symm)]
  have a : embedding A (⟨w,w₀⟩:A)=w:=rfl
  simp only [b₀,i₀,recover_map (embedding A) (fun x=>(c x).symm),RingHom.comp_apply,
    constant_eq A m,coordinate_eq A m,a,solve s n]
  exact s

end
end Three.TurnSize
