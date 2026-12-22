import ExitFourChoose

/-! Transport a clock, its radicals and an impulse combination along a field embedding. -/
namespace Three.ExitFour
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitAlphabet ExitLift
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b : Edge → ℝ} {r : Edge → E}
  {k : ℝ →+* K} {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E]


variable {L : Type} [Field L] {i' : K →+* L} {T : L → L} {s' : L} {r' : Edge → L}

omit [CharZero E] [CharZero K] in
lemma push (u : E →+* L) (g : u.comp i=i') (t : u s=s') (h : u ∘ r=r')
    (q : Roots (i.comp k) s r a b) (f : same a b r) :
    Roots (i'.comp k) s' r' a b ∧ same a b r' := by
  subst i' s' r'
  refine ⟨⟨fun e=>(map_ne_zero u).mpr (q.live e),?_,q.height⟩,?_⟩
  · intro e
    simpa only [map_add,normSq,map_pow,RingHom.comp_apply,Function.comp_apply] using
      congrArg u (q.square e)
  intro e j d m
  exact congrArg u (f e j d m)

omit [CharZero E] [CharZero K] in
lemma pass (u : E →+* L) (g : u.comp i=i') (t : u s=s') (h : u ∘ r=r')
    (p : ι → Expr) (c : ι → K) :
    u (∑ e,i (c e)*run (i.comp k) s r a (p e)) =
      ∑ e,i' (c e)*run (i'.comp k) s' r' a (p e) := by
  subst i' s' r'
  simp only [map_sum,map_mul,transport]
  rfl

end
end Three.ExitFour
