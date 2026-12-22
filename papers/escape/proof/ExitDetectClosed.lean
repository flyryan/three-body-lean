import ExitDetectAlgebraic

/-! Over an algebraically closed differential field, invariance forces algebraicity. -/
namespace Three.ExitDetect
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitRate ExitAlphabet ExitLift ExitFour
variable {E : Type} [Field E] [CharZero E] {s x : E} {D : E → E}
  {a b : Edge → ℝ} {r : Edge → E} {k : ℝ →+* E}
  {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr} {z : ι → E}


lemma closed [IsAlgClosed E] (clock : Clock k D s)
    (q : Roots k s r a b) (o : isolated l a) (u : same a b r)
    (rank : spans l p) (c : ι → E) (m₀ : ∀ e,D (c e)=0)
    (eq : D x=∑ e,c e*run k s r a (p e))
    (fix : rigid D s x) : ∀ e,c e=0 := by
  let K:=LineFlex.constants clock.law
  have : IsAlgClosed K:=LineGaps.closed clock.law
  let j : ℝ →+* K:=k.codRestrict K clock.real
  let v : ι → K:=fun e=>⟨c e,m₀ e⟩
  obtain ⟨i,m⟩:=LinePlaces.variable_map (i:=K.subtype) clock.law clock.step (fun a=>a.property)
  have alg : AlgebraicOver i.fieldRange.subtype x := by
    by_contra h
    obtain ⟨W,d,y,f⟩:=LineKinetic.vary h
    have g (e : K) : W (K.subtype e)=0:=y ⟨_,⟨_,m.base e⟩⟩
    exact one_ne_zero (f.symm.trans
      (fix W ⟨d,fun w n=>g ⟨w,n⟩,y ⟨_,⟨_,m.var⟩⟩⟩))
  intro e
  have h:=algebraic (k:=j) m clock.law clock.step (fun a=>a.property) q o u rank v eq alg e
  exact (congrArg K.subtype h).trans (map_zero _)

end
end Three.ExitDetect
