import LineNormalsReflection

/-! Positive weights for successive gaps make the sum of residues nonzero -/
namespace Three.LineNormals
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare ComplexConjugate
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {N : ℕ} {c : ℕ → E} {A B F : Ray ℂ} {S : Subring K} {x y : ℂ} {r s t : ℝ}


lemma independent.left (i : independent x y) : x ≠ 0 :=
  fun e => i (by rw [e,map_zero,zero_mul,mul_zero])

lemma independent.flip (i : independent x y) : independent y x :=
  Ne.symm i

lemma independent.next (i : independent x y) : independent y (x+y) := by
  intro h
  rw [map_add] at h
  apply i
  linear_combination -h

lemma independent.last (i : independent x y) : independent (x+y) x := by
  intro h
  rw [map_add] at h
  apply i
  linear_combination -h

lemma weighted (i : independent x y) (a : 0 < r) (s : ℝ) : (r:ℂ)*x+s*y ≠ 0 := by
  intro h
  have k := congrArg (conj : ℂ → ℂ) h
  rw [map_add,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,map_zero] at k
  have q : (r:ℂ)*(x*conj y-y*conj x) = 0 := by linear_combination conj y*h-y*k
  have b : (r:ℂ) ≠ 0 := by exact_mod_cast a.ne'
  exact (mul_ne_zero b (sub_ne_zero.mpr i)) q

lemma weight (i : x ≠ 0) (r : ℝ) :
    (ray x r).r = ((r/Complex.normSq x:ℝ):ℂ)*x := by
  have a : conj x ≠ 0 := by simpa using i
  change (r:ℂ)/conj x = _
  rw [Complex.ofReal_div,←Complex.mul_conj]
  field_simp

lemma positive (i : independent x y) (a : 0 < r) (b : 0 < t) (s : ℝ) :
    (ray x r).r+(ray y s).r+(ray (x+y) t).r ≠ 0 := by
  rw [weight i.left,weight i.flip.left,weight i.last.left]
  have e := weighted i (add_pos (div_pos a (Complex.normSq_pos.mpr i.left))
    (div_pos b (Complex.normSq_pos.mpr i.last.left)))
    (s/Complex.normSq y+t/Complex.normSq (x+y))
  rw [Complex.ofReal_add,Complex.ofReal_add] at e
  intro j
  apply e
  linear_combination j

end
end Three.LineNormals
