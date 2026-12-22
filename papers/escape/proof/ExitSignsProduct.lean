import ExitPrimitiveFinal

/-! A simple branch point excludes a square after dividing by any regular nonzero product. -/
namespace Three.ExitSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


lemma rootParity {α : K} {p q t : K[X]} (h : IsRelPrime p q)
    (e : q^2*sqLine a b=p^2*t) (l : (α+a)^2+b=0) (n : α+a≠0)
    (w : eval α t≠0) : False := by
  have z : eval α (sqLine a b)=0:=by simpa [sqLine] using l
  have y:=congrArg (Polynomial.eval α) e
  simp only [eval_mul,eval_pow,z,mul_zero] at y
  have root : eval α p=0:=sq_eq_zero_iff.mp ((mul_eq_zero.mp y.symm).resolve_right w)
  have non : eval α q ≠ 0 := by
    intro d₀
    exact not_isUnit_X_sub_C α (h (dvd_iff_isRoot.mpr root) (dvd_iff_isRoot.mpr d₀))
  have dz : eval α (Polynomial.derivative (sqLine a b))≠0 := by
    simp [sqLine,derivative_pow,n]
  have v:=congrArg (fun x : K[X]=>eval α (Polynomial.derivative x)) e
  simp only [derivative_mul,derivative_pow,eval_add,eval_mul,eval_pow,z,mul_zero,root,
    zero_pow (by decide : 2≠0),show (2:ℕ)-1=1 by decide,pow_one,zero_mul,
    add_zero,zero_add] at v
  exact mul_ne_zero (pow_ne_zero 2 non) dz v

omit [CharZero E] in
lemma nonsquare {α : K} {t : K[X]} (m : Param i s j)
    (l : (α+a)^2+b=0) (u : α+a≠0) (w : eval α t≠0)
    (q : r^2=normSq s (i a) (i b)) (g : x^2=polyMap j t)
    (n : x≠0) : r/x ∉ j.fieldRange := by
  intro h
  obtain ⟨p,k,_,e,z⟩:=LinePolynomial.cover j h
  rw [←mul_div_assoc,div_eq_iff n] at z
  have y:=congrArg (· ^ 2) z
  simp only [mul_pow,q,g] at y
  refine rootParity e ?_ l u w
  have j₀ : Function.Injective (polyMap j):=
    j.injective.comp (LineChart.parameter K).inj
  apply j₀
  rw [map_mul,map_pow,map_mul,map_pow,ExitFlip.parameter m]
  exact y

end
end Three.ExitSigns
