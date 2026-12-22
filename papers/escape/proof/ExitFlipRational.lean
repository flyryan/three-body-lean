import ExitFlipRoots

/-! Two lengths with a separated simple branch point have nonrational quotient. -/
namespace Three.ExitFlip
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


omit [CharZero K] [CharZero E] in
lemma parameter (m : Param i s j) (a b : K) :
    polyMap j (sqLine a b)=normSq s (i a) (i b) := by
  rw [sqLine,map_add,map_pow,map_add,m.const,m.const,m.X,normSq]

omit [CharZero E] in
lemma irrational (m : Param i s j) (u : SplitPair a b c d)
    (q : r^2=normSq s (i a) (i b)) (g : x^2=normSq s (i c) (i d))
    (n : x≠0) : r/x ∉ j.fieldRange := by
  intro h
  obtain ⟨p,k,_,e,l⟩:=LinePolynomial.cover j h
  rw [←mul_div_assoc,div_eq_iff n] at l
  have y:=congrArg (· ^ 2) l
  simp only [mul_pow,q,g] at y
  apply parity u e
  have t : Function.Injective (polyMap j):=
    j.injective.comp (LineChart.parameter K).inj
  apply t
  rw [map_mul,map_pow,map_mul,map_pow,parameter m,parameter m]
  exact y

omit [CharZero K] [CharZero E] in
lemma basic (m : Param i s j) (a b : K) :
    normSq s (i a) (i b) ∈ j.fieldRange := by
  have p : s∈j.fieldRange:=⟨_,m.var⟩
  exact j.fieldRange.add_mem (j.fieldRange.pow_mem
    (j.fieldRange.add_mem p ⟨_,m.base a⟩) 2) ⟨_,m.base b⟩

end
end Three.ExitFlip
