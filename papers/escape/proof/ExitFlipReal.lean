import ExitFlipRational

/-! Distinct positive monic free-distance quadratics separate over closed constants. -/
namespace Three.ExitFlip
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


variable {A B C T : ℝ}

omit [CharZero K] in
lemma nonreal (k : ℝ →+* K) (p : 0 < B) {α : K} (q : α^2= -k B) (t : ℝ) :
    α ≠ k t := by
  intro e
  rw [e,←map_pow,←map_neg] at q
  have w:=k.injective q
  nlinarith [sq_nonneg t]

lemma separate [IsAlgClosed K] (k : ℝ →+* K) (p : 0 < B)
    (d : A≠C ∨ B≠T) : SplitPair (k A) (k B) (k C) (k T) := by
  obtain ⟨α,q⟩:=IsAlgClosed.exists_pow_nat_eq (-k B) (show 0<2 by decide)
  refine ⟨α-k A,?_,?_,?_⟩
  · rw [sub_add_cancel,q,neg_add_cancel]
  · rw [sub_add_cancel]; simpa using nonreal k p q 0
  intro h
  by_cases e : A=C
  · subst C
    rw [sub_add_cancel,q,neg_add_eq_zero] at h
    exact d.resolve_left (not_not.mpr rfl) (k.injective h)
  have n:=sub_ne_zero.mpr (Ne.symm e)
  have w:=(map_ne_zero k).mpr n
  apply nonreal k p q ((B-T-(C-A)^2)/(2*(C-A)))
  rw [map_div₀,map_mul,map_ofNat,map_sub,map_sub,map_pow]
  apply (eq_div_iff (mul_ne_zero two_ne_zero w)).mpr
  simp only [map_sub]
  linear_combination h-q

end
end Three.ExitFlip
