import ScaleBoundUpper

/-! Introduce a scale variable and keep it as an extra coordinate. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {I J : Ideal R} {P : R} {S : Set Snapshot}


def dilate : R →+* R[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (fun j => X*C (MvPolynomial.X j))

def sweep : R[X] →+* R[X] := eval₂RingHom dilate X

def raised (I : Ideal R) : Ideal R[X] := RingHom.ker ((mapRingHom (Ideal.Quotient.mk I)).comp sweep)

lemma raised_prime (p : I.IsPrime) : (raised I).IsPrime := RingHom.ker_isPrime _

lemma sweep_const (f : R) : sweep (C f)=dilate f := Polynomial.eval₂_C _ _

lemma sweep_var : sweep X=X := Polynomial.eval₂_X _ _

lemma formula (f : R[X]) :
    f∈raised I ↔ ∀ n, (sweep f).coeff n∈I := by
  change Polynomial.map (Ideal.Quotient.mk I) (sweep f)=0 ↔ _
  constructor
  · intro h n
    have i := congrArg (fun p : (R ⧸ I)[X] => p.coeff n) h
    simpa only [coeff_zero,coeff_map,Ideal.Quotient.eq_zero_iff_mem] using i
  intro h
  ext n
  rw [coeff_map,coeff_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h n)

lemma mono (i : I≤J) : raised I≤raised J :=
  fun f h => (formula f).mpr (fun n => i ((formula f).mp h n))

lemma clear (p : R) : ∃ f : R[X], ∃ n : ℕ, sweep f=X^n*C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (MvPolynomial.C a),0,?_⟩
    rw [sweep_const,dilate,MvPolynomial.eval₂Hom_C,pow_zero,one_mul]
    rfl
  | add p q i j =>
    obtain ⟨f,n,u⟩ := i
    obtain ⟨g,m,v⟩ := j
    refine ⟨X^m*f+X^n*g,n+m,?_⟩
    rw [map_add,map_mul,map_pow,sweep_var,map_mul,map_pow,sweep_var,u,v,map_add,pow_add]
    ring
  | mul_X p j i =>
    obtain ⟨f,n,u⟩ := i
    refine ⟨f*C (MvPolynomial.X j),n+1,?_⟩
    rw [map_mul,u,sweep_const,dilate,MvPolynomial.eval₂Hom_X',map_mul,pow_succ]
    ring

end
end Three.ScaleBound
