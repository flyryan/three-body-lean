import TurnLiftScale

/-! Nonvanishing and scale derivative of the lifted rational energy. -/
namespace Three.TurnLift
noncomputable section
open TurnMotion IsoCoefficient LineChart IsoDerivative IsoConic IsoRatio ZPlane LinePole LogPole LineField Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {D Z : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {k j h r s σ B I : K}
  {x y u v d α β γ P Q T z : L} {F : L → L}


theorem verified (o : Scale K δ) (t : LineField.Chart (put (FieldOf K)) D Z δ)
    (g : IsoParameters.Shape k j) (i : I^2= -1) (sg : σ= -1 ∨ σ=1)
    (n : B≠0) (nr : r≠0) (ns : s≠0) (h : K) :
    radial k j h r s σ B≠0 ∧ Z (radial k j h r s σ B) =
      put (FieldOf K) (C (scalar K h))-radial k j h r s σ B-multiplier k j σ B := by
  have q:=input o g h nr ns
  obtain ⟨w,l⟩:=TurnSigned.data q t.dz (imaginary i) (o.fixed _) (mark sg)
    (square_ne n) (charge o B)
  constructor
  · have j:=(TurnAxis.ends t l).1.local_data.pole.ne
    rw [radial,TurnSigned.total,IsoParameters.expression t.inj q.toShape]
    exact j
  have d:=TurnAxis.weight t (TurnAxis.axis_gap t l) (IsoCoefficient.axis t q) l.fixed l.scaling
  rw [radial,TurnSigned.total,t.dy.add,IsoCoefficient.weight t q]
  change Z (multiplier k j σ B)= -2*multiplier k j σ B at d
  unfold multiplier at d ⊢
  rw [d]
  ring

end
end Three.TurnLift
