import ScaleBoundChain

/-! The contracted prime is exactly the ideal tested on real copies of the positions. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {I J : Ideal R} {P : R} {S : Set Snapshot}


lemma visit (p : R) (q : Idx → ℝ) (t : ℝ) :
    Polynomial.eval t (Polynomial.map (MvPolynomial.eval q) (dilate p))=
      MvPolynomial.eval (t • q) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [dilate,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_C,eval_C,
      MvPolynomial.eval_C,MvPolynomial.eval_C]
  | add p r i j =>
    rw [map_add,Polynomial.map_add,eval_add,i,j,map_add]
  | mul_X p j i =>
    rw [map_mul,Polynomial.map_mul,eval_mul,i,dilate,MvPolynomial.eval₂Hom_X',
      Polynomial.map_mul,map_X,map_C,eval_mul,eval_X,eval_C,MvPolynomial.eval_X,
      map_mul,MvPolynomial.eval_X,Pi.smul_apply,smul_eq_mul]

lemma cone (S : Set Snapshot) : base (raised (positionEquations S))=Projective.cone S := by
  ext p
  change C p∈raised (positionEquations S) ↔ _
  rw [formula,sweep_const]
  constructor
  · intro y r i t
    rw [←visit]
    have z : Polynomial.map (MvPolynomial.eval r.1.pair) (dilate p)=0 := by
      ext n
      rw [coeff_map,coeff_zero]
      exact y n r i
    rw [z,eval_zero]
  intro y n r i
  have z : Polynomial.map (MvPolynomial.eval r.1.pair) (dilate p)=0 := by
    apply Polynomial.funext
    intro t
    rw [visit,eval_zero]
    exact y r i t
  have a := congrArg (fun f : ℝ[X] => f.coeff n) z
  simpa only [coeff_map,coeff_zero] using a

lemma contracted (p : (cartEquations S).IsPrime) : (positionEquations S).IsPrime := by
  rw [←Freedom.positions]
  exact Freedom.base_prime (Ideal.comap_isPrime _ _)

theorem bound (p : (cartEquations S).IsPrime) :
    (positionEquations S).height≤(Projective.cone S).height+1 := by
  have k := contracted p
  simpa only [cone] using (lower k).trans (upper (raised_prime k))

end
end Three.ScaleBound
