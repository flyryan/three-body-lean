import LinePolynomialFinal

/-! Remove the two possible simple poles of the mean. -/
namespace Three.LineMean
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c r t : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


def part (i : K →+* E) (s x : E) (r t : K) := x - i r / s - i t / (1+s)

def form (i : K →+* E) (s : E) (a b c w U V : K) :=
  i (2*(a+b))*s^2+i U*s+i V+i (2*(b+c))/s+i (LineWall.cap a c w)/(1+s)

omit [CharZero K] [CharZero E] in
theorem basic (h : Param i s j) (x₀ : x∈j.fieldRange) (r t : K) :
    part i s x r t ∈ j.fieldRange := by
  have l (k : K) : i k∈j.fieldRange := ⟨_,h.base k⟩
  have m : s∈j.fieldRange := ⟨_,h.var⟩
  exact j.fieldRange.sub_mem (j.fieldRange.sub_mem x₀ (j.fieldRange.div_mem (l _) m))
    (j.fieldRange.div_mem (l _) (j.fieldRange.add_mem j.fieldRange.one_mem m))

omit [CharZero K] [CharZero E] in
theorem at_zero (n : s≠0) (h : Value P s 0)
    (v : (s*x-P.i r)/s ∈ P.S) (t : K) : part P.i s x r t∈P.S := by
  rw [sub_div,mul_div_cancel_left₀ _ n] at v
  unfold part
  exact P.S.sub_mem v ((P.const t).div (P.one.add h) (by simp)).reg

omit [CharZero K] [CharZero E] in
theorem at_minus (n : 1+s≠0) (h : Value P (1+s) 0)
    (v : ((1+s)*x-P.i t)/(1+s) ∈ P.S) (r : K) : part P.i s x r t∈P.S := by
  rw [sub_div,mul_div_cancel_left₀ _ n] at v
  have a : Value P s (-1) := by simpa using h.sub P.one
  rw [part,sub_right_comm]
  exact P.S.sub_mem v ((P.const r).div a (by simp)).reg

end
end Three.LineMean
