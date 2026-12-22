import IsoEquationBase

/-! Conversion to both end charts without any root or order assumptions. -/
namespace Three.IsoEquation
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoEnds LineBranch LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


set_option maxHeartbeats 800000 in
theorem small (P : LineValue.Point K E) (l : Law D) (g : D R=1) (s : Sol D R b (P.i e)) :
    SmallEnd P (logD D R) R (R*b) e := by
  obtain ⟨a,c⟩ := forward l g b
  unfold SmallEnd Eqn
  rw [apply_stack]
  simp only [Row.op,c]
  simp only [a,lift,q₀,p₀,t₀,map_neg,map_ofNat,map_one,map_sub]
  unfold Sol polynomial at s
  linear_combination s

set_option maxHeartbeats 900000 in
theorem large (P : LineValue.Point K E) (l : Law D) (g : D R=1) (n : R≠0)
    (s : Sol D R b (P.i e)) :
    Large P (logD (reverseD D R) R⁻¹) R⁻¹ (R⁻¹^2*b) e := by
  obtain ⟨a,c⟩ := backward l g n b
  unfold Large Eqn
  rw [apply_stack]
  simp only [Row.op,c]
  simp only [a,lift,qᵢ,pᵢ,tᵢ,map_neg,map_ofNat,map_one,map_zero]
  unfold Sol polynomial at s
  apply mul_left_cancel₀ (pow_ne_zero 8 n)
  rw [mul_zero]
  field_simp
  linear_combination s

end
end Three.IsoEquation
