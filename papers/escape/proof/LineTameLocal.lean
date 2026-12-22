import LineWallFinal

/-! Discrete local powers and logarithms of local units. -/
namespace Three.LineTame
noncomputable section
open ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {z x y : E} {H D : E → E} {q : ℚ}


/-- This is the only residue-field hypothesis. The field K will be algebraically closed. -/
def Full (P : LineValue.Point K E) := ∀ x∈P.S, ∃ k, Value P x k

structure Data (P : LineValue.Point K E) (H : E → E) (z : E) : Prop where
  law : Law H
  vanish : Value P z 0
  nz : z≠0
  hz : H z=z
  fixed : ∀ k, H (P.i k)=0
  full : Full P
  bounded : ∃ m : ℕ, ∀ x∈P.S, P.u^m * H x ∈ P.S

omit [CharZero K] [CharZero E] in
theorem small_factor (k : Value P x 0) (n : x ≠ 0) :
    ∃ e : ℕ, e ≠ 0 ∧ ∃ y ∈ P.S, y⁻¹ ∈ P.S ∧ y≠0 ∧ x=P.u^e*y := by
  obtain ⟨m,y,h,g,rfl⟩ := P.loc.unit_part k.reg n
  refine ⟨m,?_,y,h,g,fun a => n (by rw [a,mul_zero]),rfl⟩
  rintro rfl
  rw [pow_zero,one_mul] at n k
  exact P.loc.impossible (Value.small.mp k) g n

omit [CharZero K] [CharZero E] in
theorem small_product (p : Value P x 0) (y₀ : y ∈ P.S) : Value P (x*y) 0 :=
  Value.small.mpr ((Value.small.mp p).times y₀)

omit [CharZero K] [CharZero E] in
theorem log_unit (s : Stable P.S H) (h : x∈P.S) (k : x⁻¹∈P.S) :
    ratio H x ∈ P.S := by
  rw [ratio,div_eq_mul_inv]
  exact P.S.mul_mem (s _ h) k

omit [CharZero K] [CharZero E] in
theorem inverse_unit (h : Value P x 0) (n : x ≠ 0) : x⁻¹∉P.S :=
  fun t => P.loc.impossible (Value.small.mp h) t n

omit [CharZero K] [CharZero E] in
theorem ratio_logD (D : E → E) (z x : E) : ratio (logD D z) x = z*ratio D x := by
  rw [ratio,logD,ratio,mul_div_assoc]

end
end Three.LineTame
