import LineGapsFinal

/-! The two integer readings refer to exactly the same rational averages. -/
namespace Three.LineJoint
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {a b c t : ℝ} {k : ℝ →+* K} {s x A B : E} {D : E → E}
  {i : K →+* E} {j : FieldOf K →+* E} {F X Y : Fin (n+1) → E}


def Both (a b c t : ℝ) :=
  ∃ (n : ℕ) (q : Fin (n+1) → ℚ) (w : ℚ) (N : ℕ) (k g : ℤ),
    (∀ l, q l<1) ∧ 0≤w ∧ w≤1 ∧ 0<N ∧ (k:ℚ)=N*avg q ∧ (g:ℚ)= -3*N*w ∧
    k < (N:ℤ) ∧ Balance a b c t N k (-(N:ℤ)) 0 g

theorem clear {q : Fin (n+1) → ℚ} {w : ℚ}
    (h : ∀ j, q j < 1) (l : 0≤w) (r : w≤1)
    (e : slope a b c t*((avg q : ℚ):ℝ) =
      LineBalance.first a b c t + 3*(w:ℝ)*(a+c)/(1+t)^3) :
    Both a b c t := by
  let y := avg q
  have v : y<1 := less h
  have d : 0 < y.den := y.den_pos
  have b' : 0 < w.den := w.den_pos
  have n : 0 < (y.den:ℝ) := by positivity
  have p : 0 < (w.den:ℝ) := by positivity
  have u : y.num < (y.den:ℤ) := by
    have g : (y:ℝ)<1 := by exact_mod_cast v
    rw [Rat.cast_def,div_lt_iff₀ n,one_mul] at g
    exact_mod_cast g
  refine ⟨_,q,w,y.den*w.den,y.num*(w.den:ℤ),-3*w.num*(y.den:ℤ),h,l,r,
    Nat.mul_pos d b',?_,?_,?_,?_⟩
  · change _=(_ : ℚ)*y
    push_cast
    rw [mul_comm (y.den:ℚ),mul_assoc, Rat.den_mul_eq_num, mul_comm]
  · push_cast
    linear_combination (3:ℚ)*(y.den:ℚ)*Rat.den_mul_eq_num w
  · rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right u (by positivity)
  change _*((y:ℚ):ℝ)=_ at e
  unfold Balance
  push_cast
  rw [Rat.cast_def,Rat.cast_def,LineBalance.first] at e
  linear_combination (norm := field_simp) (y.den:ℝ)*(w.den:ℝ)*e
  ring

end
end Three.LineJoint
