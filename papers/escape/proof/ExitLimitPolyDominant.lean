import ExitPoleFinal

/-! A strict degree gap forces a polynomial solution to be constant. -/
namespace Three.ExitLimitPoly
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitPole
variable {K : Type} [Field K] [CharZero K] {N P B L T : K[X]}
  {E : Type} [Field E] {D : E → E} {x : E} {ι : FieldOf K →+* E}


lemma low (h : T.natDegree+2≤N.natDegree) (c : P.natDegree+2≤N.natDegree)
    (e : N*derivative B + T*B=P) : B=C (B.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra q
  have n : N ≠ 0 := by intro a; rw [a,natDegree_zero] at h; omega
  have l : (N*derivative B).natDegree ≤ max P.natDegree (T*B).natDegree := by
    rw [eq_sub_iff_add_eq.mpr e]
    exact natDegree_sub_le _ _
  have r : (T*B).natDegree ≤ T.natDegree+B.natDegree := natDegree_mul_le
  rw [natDegree_mul n (derivative_ne_zero.mpr q),natDegree_derivative] at l
  omega

omit [CharZero K] in
lemma coprime [IsAlgClosed K] (s : simple N) (h : L ∣ N) :
    IsCoprime L (derivative N) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=K) (K:=K) (p:=L) (q:=derivative N)]
  intro a
  change eval a L≠0 ∨ eval a (derivative N)≠0
  by_cases k : L.eval a=0
  · obtain ⟨Q,h⟩:=h
    exact Or.inr (s a (by rw [h,eval_mul,k,zero_mul]))
  exact Or.inl k

lemma factor [IsAlgClosed K] (s : simple N) (n : L≠0) (h : L ∣ N)
    (t : 2*N*derivative L-derivative N*L=2*L*T)
    (d : T.natDegree+2≤N.natDegree) (c : P.natDegree+2≤N.natDegree)
    (e : 2*N*derivative B-derivative N*B=2*(L*P)) :
    ∃ a : K,P=T*C a := by
  have f : L ∣ derivative N*B := by
    rw [show derivative N*B=2*N*derivative B-2*(L*P) by linear_combination -e]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨U,rfl⟩ := (coprime s h).dvd_of_dvd_mul_left f
  rw [derivative_mul] at e
  have z : N*derivative U+T*U=P := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K[X])≠0) n)
    linear_combination e - U*t
  refine ⟨U.coeff 0,?_⟩
  rw [low d c z,derivative_C,mul_zero,zero_add] at z
  exact z.symm

end
end Three.ExitLimitPoly
