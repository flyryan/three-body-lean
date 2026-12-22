import BranchDenominator

/-! Parameters on the rational locus and the effect of a change by a unit. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}


variable {A : Type*} [CommRing A] [IsNoetherianRing A] {p : A} {i : A →+* E}

lemma from_prime [CharZero E] {k : Type*} [Field k] [CharZero k] (ι : k →+* A)
    (j : Function.Injective i) (h : Prime p) : Parameter (Locus.atPrime i h) (i p) := by
  refine ⟨Locus.image _ _ _,(map_ne_zero_iff _ j).mpr h.ne_zero,Locus.nonunit j h,
    ?_,Locus.reduced j h,Locus.noetherian j h⟩
  simpa only [Nat.cast_one,one_add_one_eq_two] using Locus.integers j h ι 1

lemma Parameter.times (a : Parameter S u)
    (m : v∈S) (n : v≠0) (b : v⁻¹∈S) (e : t=u*v) : Parameter S t := by
  subst t
  exact a.renew (S.mul_mem a.mem m) (mul_ne_zero a.ne n)
    ⟨v⁻¹,b,(mul_inv_cancel_right₀ n _).symm⟩ ⟨v,m,rfl⟩

lemma Parameter.no (a : Parameter S u) (m : y⁻¹∈S) (n : y≠0) (p : Multiple S u y) :
    False := by
  obtain ⟨b,l,e⟩ := p
  have z : u*(b*y⁻¹)=1 := by rw [←mul_assoc,←e,mul_inv_cancel₀ n]
  exact a.missing ((inv_eq_of_mul_eq_one_right z).symm ▸ S.mul_mem l m)

lemma Parameter.pole (a : Parameter S u) (m : y⁻¹∈S) (n : y≠0)
    (h : y∈S) (b : v∈S) (c : LogPole.Clears S u x)
    (e : u*(x*x)=y+u*v) : False := by
  have z := simple_pole a.mem a.red a.ne c
    (show u*(x*x)∈S by rw [e];exact S.add_mem h (S.mul_mem a.mem b))
  apply a.no m n
  simpa only [e,add_sub_cancel_right] using z.minus (show Multiple S u (u*v) from ⟨_,b,rfl⟩)

end
end Three.Branch
