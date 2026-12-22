import TurnMotionFinal

/-! Coefficients of weight minus two and the scaled energy expression. -/
namespace Three.TurnLift
noncomputable section
open TurnMotion IsoCoefficient LineChart IsoDerivative IsoConic IsoRatio ZPlane LinePole LogPole LineField Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {D Z : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {k j h r s σ B I : K}
  {x y u v d α β γ P Q T z : L} {F : L → L}


def square (B : K) := scalar K B/(coordinate K)^2
def radial (k j h r s σ B : K) := TurnSigned.total (put (FieldOf K))
  (scalar K k) (scalar K j) (scalar K h) (weightOf r) (weightOf s) (scalar K σ) (square B)
def multiplier (k j σ B : K) := TurnAxis.spin (put (FieldOf K))
  (IsoParameters.coordinate (put (FieldOf K)) (scalar K k) (scalar K j)) (scalar K σ) (square B)

omit [CharZero K] in
theorem square_ne (b : B≠0) : square B≠0 :=
  div_ne_zero ((map_ne_zero_iff _ (scalar K).injective).mpr b) (pow_ne_zero 2 (ordinary K))

omit [CharZero K] in
theorem charge (a : Scale K δ) (B : K) : δ (square B)= -2*square B := by
  rw [square,IsoRatio.quotient a.law (pow_ne_zero 2 (ordinary K)),a.fixed,
    pow_two,prodD a.law (coordinate K),a.radial]
  field_simp [ordinary K]
  ring

omit [CharZero K] in
theorem mark (g : σ= -1 ∨ σ=1) : scalar K σ= -1 ∨ scalar K σ=1 := by
  rcases g with rfl|rfl
  · left;rw [map_neg,map_one]
  right;rw [map_one]

omit [CharZero K] in
theorem imaginary (e : I^2= -1) : (scalar K I)^2= -1 := by
  rw [←map_pow,e,map_neg,map_one]

end
end Three.TurnLift
