import LineMeanFinite

/-! The form of the mean is forced, including its leading term and both principal parts. -/
namespace Three.LineMean
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c r t : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


omit [CharZero K] [CharZero E] in
theorem infinity (h : Side P (reverseD D s) s⁻¹ (fun j => F j/s) b a) (r t : K)
    (n : s≠0) : Value P (s⁻¹^2*part P.i s (avg F) r t) (2*(a+b)) := by
  obtain ⟨_,q⟩ := h.mean
  have m := q.leading
  rw [avg_div,div_eq_mul_inv,mul_comm (avg F),←mul_assoc,←sq,add_comm b a] at m
  have g := h.localData.vanish
  have j := inverse n g
  have k := (m.sub ((g.pow 2).mul ((P.const r).mul g))).sub
    ((g.pow 2).mul ((P.const t).mul j))
  rw [part,mul_sub,mul_sub,div_eq_mul_inv,div_eq_mul_inv]
  simpa using k

omit [CharZero K] [CharZero E] in
theorem formula [IsAlgClosed K] (r : Ends i D s a b c F w)
    (m : Param i s j) (h : avg F∈j.fieldRange) :
    ∃ U V : K, avg F = form i s a b c (w:K) U V := by
  obtain ⟨P,g,u⟩ := r.reverse
  have n : s ≠ 0 := by simpa using u.localData.nz
  subst i
  obtain ⟨U,V,e⟩ := m.leading n rfl u.localData.vanish
    (basic m h _ _) (finite r) (infinity u _ _ n)
  refine ⟨U,V,?_⟩
  unfold part at e
  unfold form
  linear_combination e

end
end Three.LineMean
