import TurnLiftWeight

/-! The lifted chart evaluates to the actual squared velocity product. -/
namespace Three.TurnLift
noncomputable section
open TurnMotion IsoCoefficient LineChart IsoDerivative IsoConic IsoRatio ZPlane LinePole LogPole LineField Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {D Z : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {k j h r s σ B I : K}
  {x y u v d α β γ P Q T z : L} {F : L → L}


variable (p : Placed ι T (down (ι I) x y) i ρ)
  (a : IsoConic.Cover (ι I) (ι k) (ι j) x y d T)
  (w : Spin P Q (ι σ) (ι B))
include p a w

omit [CharZero K] in
theorem term :
    ρ (multiplier k j σ B)= -(amount P Q x y)/4 := by
  have n:ρ (put (FieldOf K) (C (square B)))=ι B/(down (ι I) x y)^2 := by
    change ρ (scalar (FieldOf K) (square B))=_
    rw [p.upper,square,map_div₀,map_pow,p.lower,p.origin]
  rw [multiplier,TurnAxis.spin,TurnAxis.gap,map_div₀,map_pow,map_sub,IsoCoefficient.read p,n,
    IsoCoefficient.constant p]
  exact signed w a

omit [CharZero K] in
theorem image (nr : α≠0) (hr : ι r=α) (hs : ι s=eta (ι I) (ι k) (ι j) α (β/α))
    (ha : ι h=TurnMotion.energy x y u v d α β P Q/2) :
    ρ (radial k j h r s σ B)=vel (ι I) u v*bar (ι I) u v := by
  rw [radial,TurnSigned.total,map_add,IsoCoefficient.energy p,hr,hs,ha,a.energy,
    mul_div_cancel₀ _ nr,kinetic a.sq]
  have z:=term p a w
  unfold multiplier at z
  rw [z,TurnMotion.energy,TurnMotion.potential]
  ring

end
end Three.TurnLift
