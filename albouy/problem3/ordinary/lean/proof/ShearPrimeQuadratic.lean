import ShearPrimeOdd

/-! A nondegenerate triangle gives two different prime quadratic polynomials over an ordered field. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma degree (j : y ⋆₃ y=1) (x : V E) : (qline x y).natDegree=2 :=
  natDegree_quadratic (j.trans_ne one_ne_zero)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma monic (j : y ⋆₃ y=1) (x : V E) : (qline x y).Monic := by
  rw [qline,j,map_one,one_mul,add_assoc]
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
  exact lt_of_le_of_lt degree_C_le (by norm_num)

lemma prime (u : x ×₃ y≠0) (j : y ⋆₃ y=1) : Prime (qline x y) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree j];decide
  intro t
  change (qline x y).eval t≠0
  rw [qeval,lengthAt]
  refine (Umbilic.pos ?_).ne'
  intro e
  have h := congrArg (fun z => z ×₃ y) e
  simp only [sum_cross,scaled_cross,cross_self,smul_zero,add_zero,zero_cross] at h
  exact u h

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma different [CharZero E] (j : y ⋆₃ y=1) (x : V E) : qline (x+y) y≠qline x y := by
  intro e
  have v (t : E) := congrArg (eval t) e
  have a := v 0
  have b := v 1
  rw [qeval,qeval,Shear.translate,j] at a b
  apply two_ne_zero (α:=E)
  linear_combination b-a

lemma pair (u : x ×₃ y≠0) (j : y ⋆₃ y=1) :
    Prime (qline x y) ∧ Prime (qline (x+y) y) ∧
    (¬qline x y ∣ qline (x+y) y) ∧ (¬qline (x+y) y ∣ qline x y) := by
  have v : (x+y) ×₃ y≠0 := by rwa [sum_cross,cross_self,add_zero]
  have t := different j x
  exact ⟨prime u j,prime v j,
    fun h => t (eq_of_monic_of_dvd_of_natDegree_le (monic j x) (monic j _) h
      (by rw [degree j,degree j])),
    fun h => t (eq_of_monic_of_dvd_of_natDegree_le (monic j _) (monic j x) h
      (by rw [degree j,degree j])).symm⟩

end
end Three.ShearPrime
