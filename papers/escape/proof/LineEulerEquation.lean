import LineEulerSecond

/-! Comparing the second derivative computed from the shape law and the mean. -/
namespace Three.LineEuler
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V t w : K}
  {F X A : Fin (n+1) → E}


omit [CharZero K] in
theorem mean_second (t : Charts i D s) (r : ListEq i D s a b c X A F) :
    D (D (avg F)) = LineForce.fieldQ (i a) (i b) (i c) s -
      turn (i a) (i b) (i c) s * avg (fun j => ratio D (X j)) := by
  have h : D 2=0 := by simpa only [map_ofNat] using t.fixed 2
  have g (j) : D (D (F j)) = LineForce.fieldQ (i a) (i b) (i c) s -
      turn (i a) (i b) (i c) s * ratio D (X j) := by
    rw [(r j).second,t.law.sub,prodD t.law,h,(r j).first,
      LineForce.rate t.law t.step t.nonzero t.next (t.fixed a) (t.fixed b) (t.fixed c),
      LineForce.fieldQ]
    ring
  rw [derive t.law,derive t.law]
  simp_rw [g]
  rw [avg_sub,avg_const,avg_mul]

omit [CharZero K] in
theorem force_identity (t : Charts i D s) (r : ListEq i D s a b c X A F)
    (m : avg F= form i s a b c w U V) :
    turn (i a) (i b) (i c) s * avg (fun j => ratio D (X j)) =
      LineBalance.first (i a) (i b) (i c) s + 3*i w*(i a+i c)/(1+s)^3 := by
  have k := mean_second t r
  rw [m,ddform t,LineForce.split] at k
  rw [eq_sub_iff_add_eq] at k
  rw [eq_sub_of_add_eq' k]
  unfold LineBalance.first LineWall.cap
  simp only [map_div₀,map_sub,map_add,map_mul,map_ofNat]
  field_simp [t.next,t.nonzero]
  ring

end
end Three.LineEuler
