import LineCentralBound

/-! Clear the two rational denominators in the global identity. -/
namespace Three.LineCentral
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c t : ℝ} {w : ℚ}
  {U V : K} {F X A : Fin (n+1) → E} {k : ℝ →+* K}


theorem integers {q : ℚ} (l : q<1)
    (e : slope a b c t * (q:ℝ) =
      LineBalance.first a b c t + 3*(w:ℝ)*(a+c)/(1+t)^3) :
    ∃ (N : ℕ) (k g : ℤ), 0<N ∧ k < (N:ℤ) ∧ Balance a b c t N k (-(N:ℤ)) 0 g := by
  have hn : 0 < q.den := q.den_pos
  have hd : 0 < w.den := w.den_pos
  have kn : 0 < (q.den:ℝ) := by positivity
  have kd : 0 < (w.den:ℝ) := by positivity
  have y : (q.num:ℤ)<(q.den:ℤ) := by
    have b : (q:ℝ)<1 := by exact_mod_cast l
    rw [Rat.cast_def,div_lt_iff₀ kn,one_mul] at b
    exact_mod_cast b
  refine ⟨q.den*w.den,q.num*(w.den:ℤ),-3*w.num*(q.den:ℤ),
    Nat.mul_pos hn hd,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right y (by positivity)
  unfold Balance
  push_cast
  rw [Rat.cast_def,Rat.cast_def,LineBalance.first] at e
  linear_combination (norm := field_simp) (q.den:ℝ)*(w.den:ℝ)*e
  ring

end
end Three.LineCentral
