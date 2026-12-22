import ExitFourFinal

/-! Pull back the radical equations to the common finite extension. -/
namespace Three.ExitDetect
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitRate ExitAlphabet ExitLift ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b : Edge → ℝ} {r : Edge → E}
  {k : ℝ →+* K} {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr}


open LineAdjoin

omit [CharZero K] [CharZero E] in
lemma down (m : Param i s j)
    (q : Roots (i.comp k) s r a b) (u : same a b r)
    (S : IntermediateField j.fieldRange E) (z : ∀ e,r e ∈ S) :
    Roots (((localMap S).comp (scalar K)).comp k) (localMap S (coordinate K))
      (fun e=>(⟨r e,z e⟩ : S)) a b ∧ same a b (fun e=>(⟨r e,z e⟩ : S)) := by
  refine ⟨⟨fun e=>(map_ne_zero (embedding S)).mp (q.live e),?_,q.height⟩,?_⟩
  · intro e
    apply (embedding S).injective
    simp only [normSq,map_add,map_pow,RingHom.comp_apply,coordinate_eq S m,constant_eq S m]
    exact q.square e
  intro e f g h
  exact (embedding S).injective (u _ _ g h)

end
end Three.ExitDetect
